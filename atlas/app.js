'use strict'
const get=id=>document.getElementById(id)
const e=x=>String(x??"").replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;").replaceAll("'","&#39;")
const d=JSON.parse(get('data').textContent)
const who={claude:"Claude",gpt:"GPT",lib:"mathlib",open:"Open question",lab:"Unassigned"}
const kinds={proof:"Proof",method:"Comparison",idea:"Question",context:"Undisclosed"}
const ui={
 "context":"Undisclosed connection",
 "masked":"Unnamed points",
 "expandUnits":"Expand groups",
 "groupUnits":"Fold groups",
  "status": [
    "Published",
    "Under review",
    "In progress",
    "Candidate",
    "External",
    "Unreleased"
  ],
  "legendTitle": "Colour shows status. Select to hide or restore a group.",
  "group": [
    "All",
    "1 hop",
    "2 hops",
    "All inputs",
    "Dependents"
  ],
  "research": "Research",
  "imports": "Lean imports",
  "paths": [
    "Within the current graph",
    "Only direct neighbours",
    "Direct neighbours and their neighbours",
    "Follow arrows backwards to all inputs",
    "Follow arrows forwards to all dependent modules"
  ],
  "lookup": [
    "Find a topic or contributor",
    "Find a module or declaration"
  ],
  "locate": "Find",
  "open": "Expand",
  "exit": "Collapse",
  "exitHint": "Enlarge the graph. Use Esc to return.",
  "keys": "Interactive three-dimensional graph. Arrow keys rotate, plus and minus zoom, F centres, R resets. The adjacent list also supports keyboard navigation.",
  "plus": "Zoom in",
  "minus": "Zoom out",
  "centre": "Centre on selection",
  "reset": "Reset",
  "imported": "Imports",
  "statusKey": "Status",
  "authorKey": "Source",
  "direct": "Direct import",
  "help": "Drag to rotate. Shift-drag to pan. Scroll or pinch to zoom. Drag a node to move it.",
  "captions": [
    "Near labels",
    "Key labels",
    "More labels"
  ],
  "tagToggle": "Show status",
  "none": "No match",
  "back": "← Back",
  "whole": "Full result",
  "trace": "Lean imports →",
  "source": "Lean source",
  "mathSource": "Pinned mathlib source",
  "mathNote": "Direct library entry. Imports inside mathlib are outside this graph.",
  "codeIn": "Direct imports",
  "codeOut": "Imported by",
  "thingsIn": "Incoming",
  "thingsOut": "Outgoing",
  "nodes": " nodes",
  "units": " modules",
  "edges": " edges",
  "empty": "No labelled declarations",
  "pin": "Spatial distance has no mathematical meaning.",
  "fallback": "Read the argument",
  "credits": "Shapes identify recorded AI assistance under the direction of zh3nggg.",
  "allHidden": "Keep one group visible",
  "codeDesc": " implementation modules and {n} direct mathlib entries. Each arrow goes from a dependency to the file importing it. This view does not trace uses of individual theorems.",
  "graphDesc": "Solid arrows mark uses in an argument. Dashes connect methods or comparisons. Dotted arrows lead to questions. Select a node to see the evidence.",
  "more": "How to read this map",
  "edgeSource": "Source",
  "codeCount": "Showing ",
  "inView": "Selected",
  "title": "TROIKA"
}
let mode, focusNode='', leanKey='', mapKey='main'
const defaultLean='ThreeBody.SitnikovSize.Local'
const locate=()=>d.graph.charts[0]
const spaceFoot=()=>'<a href="#index" class="indexLink">Text index ↓</a>'
const creditLink=()=>'<a href="#about">Read the key ↓</a>'
const spaceRoute=(k,code)=>code?'#lean/'+k:'#research/'+k
function reverseRoute(k,isCode){
  if(!isCode)return 'map/'+k
  const entries=Object.entries(d.graph.concepts)
  const topic=entries.find(([,n])=>n.file===k)||entries.find(([,n])=>n.extras?.includes(k)||folded[k]?.members?.includes(n.file))
  return 'map/'+(topic?.[0]||focusNode||'dimension')
}
const mapBtn=(k,v)=>`<button class="jump" data-route="map/${e(k)}">${e(v)} →</button>`
function links(items){
 return `<div class="links">${items.map(([t,u])=>`<a href="${e(u)}" target="_blank" rel="noopener noreferrer">${e(t)} ↗</a>`).join('')}</div>`
}
const graph=get('viewer')
let detail=false
const folded=d.graph.files
const detailed={...folded,...d.graph.expanded}
for(const key of d.graph.labels.groups)delete detailed[key]
const maskText=f=>f.members
 ? f.members.length+' unnamed modules are folded into this group. Expand the groups to inspect their internal connections. The group is marked in progress if any member is still being developed.'
 : 'Only an anonymous position in the module graph is shown. Library names and source identifiers are withheld. These links are outside the verified public import count.'
function inventoryText(code,q){
 if(!code)return ui.graphDesc+' '+q.topics+' additional unnamed points are shown with '+q.connections+' undisclosed connections.'
 return q.internal+' published modules, '+q.external+' mathlib entries and '+q.direct+' direct imports. Arrows run from an imported module to the importing file.'+(q.anonymous?' '+q.anonymous+' unlisted modules use opaque IDs, folded by default. Their links are counted separately.':'')
}
function inventoryStats(code,visible,edges,data,grouped){
 const n=[...visible].filter(k=>data[k].masked).length
 const m=edges.filter(x=>x[2]==='context').length
 const word=code?(grouped?'groups':'unnamed'):'unnamed'
 return (visible.size-n)+(code?' modules':' nodes')+' · '+(edges.length-m)+(code?' imports':' links')+(n?'  +  '+n+' '+word:'')
}
function changeGrouping(chosen){
 const n=d.graph.files[chosen]
 detail=!detail
 navigate('lean/'+(n.masked?(detail?n.members[0]:n.group):chosen))
}
// Direct links saved before these releases still resolve. Only published targets occur here.
const releasedTopics={"R29":"tracking","R25":"twin","R35":"scales","R40":"fitting","R42":"counts","R43":"sparse","R44":"moving","R45":"weights"}
const releasedFiles={
  "M154": "TrackingJoint",
  "M158": "TwinPlane",
  "M159": "TwinLimit",
  "M160": "TrackingControl",
  "M161": "TrackingInverse",
  "M162": "TwinMixed",
  "M163": "TrackingLower",
  "M164": "TrackingObservation",
  "M165": "TrackingTheorem",
  "M167": "TrackingTarget",
  "M168": "TrackingFlights",
  "M169": "TwinProfile",
  "M170": "TrackingGaps",
  "M171": "TwinCarrier",
  "M172": "TrackingWords",
  "M173": "TrackingDimension",
  "M174": "TrackingAlphabet",
  "M175": "TwinLocal",
  "G12": "TwinTheorem",
  "G13": "TrackingTheorem",
  "G14": "EdgeTrackTheorem",
  "G16": "HistoryClassification",
  "M246": "LogTrackClock",
  "M234": "LogTrackTargets",
  "M183": "LogTrackBlocks",
  "M200": "LogTrackPlan",
  "M191": "LogTrackObservation",
  "M232": "LogTrackFlights",
  "M208": "LogTrackDimension",
  "M184": "LogTrackTheorem",
  "M242": "TrackCostSum",
  "M228": "TrackCostCover",
  "M205": "TrackCostTime",
  "M239": "TrackCostPassage",
  "M197": "TrackCostArrival",
  "M240": "TrackCostSchedule",
  "M188": "TrackLossScale",
  "M224": "TrackLossFlights",
  "M245": "TrackLossLog",
  "M199": "EdgeTrackClock",
  "M247": "EdgeTrackPlan",
  "M194": "EdgeTrackObservation",
  "M192": "EdgeTrackFlights",
  "M206": "EdgeTrackAccuracy",
  "M220": "EdgeTrackGoal",
  "M249": "EdgeTrackProgram",
  "M244": "EdgeTrackDimension",
  "M237": "EdgeTrackTheorem",
  "M212": "TrackProductScalar",
  "M241": "TrackProductError",
  "M226": "TrackProductFlights",
  "M203": "TrackProductTime",
  "M210": "TrackProductTheorem",
  "M213": "TrackThreshold",
  "M223": "TrackThresholdPlan",
  "M235": "TrackThresholdSlow",
  "M196": "TrackThresholdTheorem",
  "M179": "DelayBase",
  "M186": "DelayCuts",
  "M209": "DelayTheorem",
  "M189": "FlexDigits",
  "M225": "FlexFlights",
  "M207": "FlexGraph",
  "M176": "FlexFamily",
  "M219": "HistoryRule",
  "M185": "HistoryClip",
  "M178": "HistoryTime",
  "M181": "HistoryFamily",
  "M193": "HistoryTheorem",
  "M229": "HistoryEnvelope",
  "M201": "HistoryThreshold",
  "M204": "HistoryDefect",
  "M198": "HistoryData",
  "M187": "HistoryColumns",
  "M217": "HistoryWindows",
  "M248": "HistoryPenalty",
  "M236": "HistoryOptimal",
  "M231": "ContinuumWalk",
  "M195": "ContinuumClock",
  "M250": "ContinuumCluster",
  "M211": "ContinuumLaw",
  "M221": "ContinuumSelect",
  "M233": "ContinuumTheorem",
  "M177": "HistoryClassification",
  "G19": "RareFlightTheorem",
  "G22": "CountTrackTheorem",
  "G20": "SegmentAbundant",
  "G21": "KernelTheorem",
  "M317": "RareFlightDefinitions",
  "M304": "RareFlightRectangle",
  "M340": "RareFlightCode",
  "M307": "RareFlightSlope",
  "M284": "RareFlightTube",
  "M345": "RareFlightBack",
  "M254": "RareFlightGrowth",
  "M331": "RareFlightCover",
  "M265": "RareFlightIndex",
  "M296": "RareFlightDimension",
  "M297": "RareFlightGauge",
  "M312": "RareFlightCounting",
  "M294": "RareFlightSpacing",
  "M274": "RareFlightOccupation",
  "M347": "RareFlightPatch",
  "M339": "RareFlightLocal",
  "M280": "RareFlightUpper",
  "M300": "RareFlightZeros",
  "M263": "RareFlightRatio",
  "M355": "RareFlightPhysical",
  "M289": "RareFlightMissing",
  "M301": "RareDigitLimit",
  "M259": "RareDigitScale",
  "M346": "RareDigitBlockScale",
  "M311": "RareDigitBlockPlan",
  "M342": "RareDigitPlan",
  "M298": "RareDigitRate",
  "M351": "RareDigitPreferred",
  "M290": "RareDigitBlockPreferred",
  "M316": "RareDigitDimension",
  "M270": "RareDigitContinuous",
  "M334": "RareFlightSpectrum",
  "M313": "RareDigitThreshold",
  "M305": "RareDigitSigned",
  "M349": "RareFlightThreshold",
  "M292": "RareDigitBoth",
  "M276": "RareFlightBoth",
  "M269": "RareFlightTheorem",
  "M310": "CountTrackBase",
  "M337": "CountTrackOffset",
  "M329": "CountTrackObstacle",
  "M333": "CountTrackPin",
  "M288": "CountTrackPrecision",
  "M253": "CountTrackQuiet",
  "M299": "CountTrackLock",
  "M287": "CountTrackScale",
  "M293": "CountTrackGrid",
  "M264": "CountTrackPlan",
  "M336": "CountTrackSeed",
  "M350": "CountTrackTime",
  "M285": "CountTrackUpper",
  "M257": "CountTrackPreferred",
  "M295": "CountTrackDimension",
  "M353": "CountTrackLinear",
  "M357": "CountTrackFrontier",
  "M327": "CountTrackPad",
  "M321": "CountTrackAbsolute",
  "M315": "CountTrackDirected",
  "M286": "CountTrackJoint",
  "M255": "CountTrackTheorem",
  "M325": "SegmentGraph",
  "M318": "SegmentCycles",
  "M303": "SegmentMean",
  "M275": "SegmentSplice",
  "M326": "SegmentOptimum",
  "M261": "SegmentClock",
  "M283": "SegmentControl",
  "M282": "SegmentOccupation",
  "M344": "SegmentIndex",
  "M278": "SegmentPressure",
  "M256": "SegmentAdjust",
  "M323": "SegmentInverse",
  "M267": "SegmentYears",
  "M335": "SegmentSupport",
  "M348": "SegmentFamily",
  "M268": "SegmentPatch",
  "M309": "SegmentTargets",
  "M324": "SegmentFlights",
  "M302": "SegmentObserved",
  "M341": "SegmentAbundant",
  "M338": "SegmentCriterion",
  "M332": "SegmentBand",
  "M356": "SegmentStack",
  "M277": "SegmentDeletion",
  "M358": "SegmentFinite",
  "M251": "KernelRows",
  "M258": "KernelSchur",
  "M266": "KernelCell",
  "M330": "KernelSeparation",
  "M262": "KernelBinary",
  "M281": "KernelScales",
  "M322": "KernelSmooth",
  "M252": "KernelTransfer",
  "M306": "KernelCriterion",
  "M343": "KernelLinear",
  "M279": "KernelDual",
  "M271": "KernelPrice",
  "M352": "KernelEscape",
  "M272": "KernelStages",
  "M308": "KernelMean",
  "M354": "KernelAttain",
  "M320": "KernelTheorem",
  "M314": "KernelNorm",
  "M328": "KernelWorst",
  "M319": "KernelVote",
  "M260": "KernelAllocate",
  "M273": "KernelLabels",
  "M291": "KernelInterpolation"
}
const familyRoutes={"R01":["ODDS","research","equality",1],"R02":["PRISM","research","R15",1],"R03":["ODDS","research","R06",1],"R04":["MATCH","research","R04",1],"R06":["MATCH","research","R07",1],"R07":["PRISM","research","R07",1],"R08":["ODDS","research","R07",1],"R10":["PRISM","research","R12",1],"R11":["PRISM","research","R14",1],"R12":["ODDS","research","R05",1],"R13":["MATCH","research","R02",1],"R14":["ODDS","research","three",1],"R18":["PRISM","research","R09",1],"R19":["PRISM","research","R13",1],"R20":["PRISM","research","R10",1],"R21":["PRISM","research","R16",1],"R22":["MATCH","research","R05",1],"R23":["ODDS","research","R04",1],"R24":["MATCH","research","R03",1],"R26":["ODDS","research","small",1],"R27":["PRISM","research","R06",1],"R28":["PRISM","research","R04",1],"R30":["PRISM","research","R08",1],"R31":["MATCH","research","R06",1],"R32":["PRISM","research","R11",1],"R33":["MATCH","research","R01",1],"R34":["ODDS","research","R01",1],"R36":["MATCH","research","R08",1],"R37":["PRISM","research","R01",1],"R38":["PRISM","research","R05",1],"R39":["ODDS","research","R03",1],"R41":["MATCH","research","R09",1],"M001":["PRISM","lean","M008",1],"G05":["PRISM","lean","G01",0],"M002":["ODDS","lean","M027",1],"G06":["ODDS","lean","G01",0],"M003":["PRISM","lean","M048",1],"G04":["PRISM","lean","G07",0],"M004":["PRISM","lean","M035",1],"G01":["PRISM","lean","G04",0],"M005":["ODDS","lean","M040",1],"G09":["ODDS","lean","G03",0],"M006":["PRISM","lean","M022",1],"M007":["ODDS","lean","M010",1],"M008":["PRISM","lean","M041",1],"M009":["ODDS","lean","M023",1],"M010":["ODDS","lean","M012",1],"M011":["PRISM","lean","M031",1],"M012":["ODDS","lean","M018",1],"M013":["MATCH","research","R07",0],"G07":["MATCH","research","R07",0],"M014":["PRISM","lean","M005",1],"M015":["PRISM","lean","M028",1],"M016":["ODDS","lean","Odds.Odd.Grid",1],"G03":["ODDS","lean","Odds.Odd.Boundary",0],"M017":["PRISM","lean","M044",1],"M018":["PRISM","lean","M014",1],"M019":["ODDS","lean","M003",1],"M020":["ODDS","lean","M034",1],"M021":["ODDS","lean","Odds.Variance.Witness",1],"G02":["ODDS","lean","Odds.Variance.Sharp",0],"M022":["ODDS","lean","M005",1],"M023":["PRISM","lean","M025",1],"M024":["ODDS","lean","M031",1],"M025":["MATCH","research","R07",0],"M026":["PRISM","lean","M056",1],"M027":["PRISM","lean","M032",1],"M028":["PRISM","lean","M037",1],"M029":["ODDS","lean","Odds.Odd.Necessary",1],"M030":["PRISM","lean","M050",1],"M031":["MATCH","research","R07",0],"M032":["ODDS","lean","M022",1],"M033":["ODDS","lean","M006",1],"M034":["PRISM","lean","M047",1],"M035":["ODDS","lean","M036",1],"M036":["ODDS","lean","M014",1],"M037":["PRISM","lean","M034",1],"M038":["ODDS","lean","M037",1],"M039":["ODDS","lean","M013",1],"M040":["MATCH","research","R07",0],"M041":["PRISM","lean","M030",1],"M042":["PRISM","lean","M033",1],"M043":["PRISM","lean","M002",1],"M044":["ODDS","lean","Odds.Odd.Large",1],"M045":["ODDS","lean","Odds.Variance.TrueSide",1],"M046":["ODDS","lean","M017",1],"M047":["PRISM","lean","M046",1],"M048":["ODDS","lean","M015",1],"M049":["ODDS","lean","M042",1],"M050":["ODDS","lean","M043",1],"M051":["MATCH","research","R07",0],"M052":["PRISM","lean","M049",1],"M053":["PRISM","lean","M003",1],"M054":["ODDS","lean","M021",1],"M055":["ODDS","lean","M041",1],"M056":["ODDS","lean","Odds.Odd.Family",1],"M057":["PRISM","lean","M021",1],"M058":["ODDS","lean","Odds.Odd.Discrete",1],"M059":["PRISM","lean","M051",1],"M060":["PRISM","lean","M059",1],"G08":["PRISM","lean","G03",0],"M061":["ODDS","lean","Odds.Odd.Clear",1],"M062":["MATCH","research","R07",0],"M063":["ODDS","lean","M032",1],"M064":["PRISM","lean","M007",1],"M065":["ODDS","lean","Odds.Odd.Continuous",1],"M066":["ODDS","lean","Odds.Odd.Variance",1],"M067":["ODDS","lean","M033",1],"M068":["ODDS","lean","M039",1],"M069":["MATCH","research","R07",0],"M070":["ODDS","lean","Odds.Variance.Sharp",1],"M071":["PRISM","lean","M004",1],"M072":["ODDS","lean","Odds.Odd.Pass",1],"M073":["MATCH","research","R07",0],"M074":["ODDS","lean","Odds.Odd.Rows",1],"M075":["PRISM","lean","M060",1],"M076":["PRISM","lean","M062",1],"M077":["ODDS","lean","M007",1],"M078":["PRISM","lean","M045",1],"M079":["PRISM","lean","M036",1],"M080":["PRISM","lean","M012",1],"M081":["ODDS","lean","Odds.Variance.FalseSide",1],"M082":["ODDS","lean","M026",1],"M083":["ODDS","lean","M011",1],"M084":["ODDS","lean","Odds.Odd.Force",1],"M085":["PRISM","lean","M024",1],"M086":["ODDS","lean","Odds.Variance.Upper",1],"M087":["PRISM","lean","M010",1],"M088":["ODDS","lean","M029",1],"M089":["PRISM","lean","M053",1],"M090":["ODDS","lean","Odds.Variance.Price",1],"M091":["PRISM","lean","M026",1],"M092":["PRISM","lean","M042",1],"M093":["ODDS","lean","M019",1],"M094":["ODDS","lean","M025",1],"M095":["PRISM","lean","M029",1],"M096":["ODDS","lean","M024",1],"M097":["ODDS","lean","M004",1],"M098":["PRISM","lean","M016",1],"M099":["PRISM","lean","M013",1],"M100":["PRISM","lean","M038",1],"M101":["ODDS","lean","M028",1],"M102":["PRISM","lean","M027",1],"M103":["PRISM","lean","M018",1],"M104":["ODDS","lean","M020",1],"M105":["PRISM","lean","M043",1],"M106":["ODDS","lean","Odds.Odd.Boundary",1],"M107":["PRISM","lean","M001",1],"M108":["ODDS","lean","M016",1],"M109":["ODDS","lean","M030",1],"M110":["MATCH","research","R07",0],"M111":["PRISM","lean","M020",1],"M112":["PRISM","lean","M054",1],"M113":["ODDS","lean","M008",1],"M114":["MATCH","research","R07",0],"M115":["ODDS","lean","Odds.Variance.Certificate",1],"M116":["ODDS","lean","M009",1],"M117":["PRISM","lean","M017",1],"M118":["PRISM","lean","M015",1],"M119":["ODDS","lean","Odds.Odd.Filler",1],"M120":["PRISM","lean","M006",1],"M121":["ODDS","lean","M002",1],"M122":["ODDS","lean","M001",1],"M123":["PRISM","lean","M039",1],"M124":["PRISM","lean","M011",1],"M125":["MATCH","research","R07",0],"M126":["PRISM","lean","M040",1],"M127":["PRISM","lean","M055",1],"M128":["PRISM","lean","M023",1],"M129":["ODDS","lean","Odds.Variance.Table",1],"M130":["PRISM","lean","M019",1],"M131":["ODDS","lean","Odds.Odd.Quarter",1],"M132":["PRISM","lean","M058",1],"M133":["PRISM","lean","M009",1],"M134":["ODDS","lean","Odds.Variance.Pair",1],"M135":["ODDS","lean","M038",1],"M136":["ODDS","lean","M035",1],"M137":["PRISM","lean","M052",1],"M138":["PRISM","lean","M057",1],"M139":["ODDS","lean","Odds.Odd.Realize",1],"M140":["PRISM","lean","M061",1],"M141":["ODDS","lean","Odds.Tail.Ranks",1],"G10":["ODDS","lean","Odds.Tail.Sharp",0],"M142":["ODDS","lean","Odds.Tail.Attain",1],"M143":["ODDS","lean","Odds.Tail.Formula",1],"M144":["MATCH","research","R02",0],"M145":["ODDS","lean","Odds.Tail.Mirror",1],"M146":["MATCH","research","R02",0],"M147":["ODDS","lean","Odds.Tail.Split",1],"M148":["ODDS","lean","Odds.Tail.Price",1],"M149":["ODDS","lean","Odds.Tail.Law",1],"M150":["ODDS","lean","Odds.Tail.FalseSide",1],"M151":["ODDS","lean","Odds.Tail.Daisy",1],"M152":["ODDS","lean","Odds.Tail.Sharp",1],"M153":["MATCH","research","R02",0],"M155":["PRISM","lean","M066",1],"G11":["PRISM","lean","G08",0],"M156":["PRISM","lean","M063",1],"M157":["PRISM","lean","M065",1],"M166":["PRISM","lean","M064",1],"M180":["PRISM","lean","M076",1],"G15":["PRISM","lean","G10",0],"M182":["PRISM","lean","M068",1],"M190":["PRISM","lean","G08",0],"M202":["PRISM","lean","M067",1],"M214":["PRISM","lean","M073",1],"M215":["PRISM","lean","M072",1],"G17":["PRISM","lean","G09",0],"M216":["PRISM","lean","M071",1],"M218":["PRISM","lean","M070",1],"M222":["ODDS","lean","M049",1],"G18":["ODDS","lean","G05",0],"M227":["PRISM","lean","M069",1],"M230":["PRISM","lean","M074",1],"M238":["ODDS","lean","M050",1],"M243":["PRISM","lean","M075",1]}
function showFamily(route,key){
  const dest=((route==='research'&&key?.[0]==='R')||(route==='lean'&&/^[MG]/.test(key)))&&Object.hasOwn(familyRoutes,key)?familyRoutes[key]:null
  get('former-location')?.remove()
  if(!dest)return
  const [family,mode,name,exact]=dest
  const note=document.createElement('p')
  note.id='former-location'
  note.className='reading'
  const link=document.createElement('a')
  link.textContent=(exact?'Open '+key:'Open the related group')+' in '+family+' ↗'
  link.href='https://zh3nggg.github.io/FORGE/#'+mode+'/'+family+'~'+name
  const record=document.createElement('a')
  record.href='https://github.com/zh3nggg/troika-three-body/blob/5958f427dc45c1d938a481ee51b9ca182ac817f2/atlas/unnamed.json'
  record.textContent='Earlier position'
  note.append('The former '+key+' entry belongs to a separate project. ',link,' · ',record)
  graph.before(note)
}
function render(){
  let [route,key]=location.hash.slice(1).split('/')
  showFamily(route,key)
  let resolved
  if(route==='research'&&Object.hasOwn(releasedTopics,key))resolved=releasedTopics[key]
  if(route==='lean'&&Object.hasOwn(releasedFiles,key))resolved='ThreeBody.SitnikovSize.'+releasedFiles[key]
  if(resolved&&Object.hasOwn(route==='lean'?folded:d.graph.concepts,resolved)){
    key=resolved
    try{history.replaceState(null,'','#'+route+'/'+resolved)}catch{}
  }
  if(['about','index'].includes(route)&&mode)return
  disposeSpace()
  mode=route==='lean'?'lean':'map'
  if(mode==='lean'){
    if(d.graph.labels.groups.includes(key))detail=false
    if(d.graph.labels.modules.includes(key))detail=true
    d.graph.files=detail?detailed:folded
    d.graph.positions.code=detail?d.graph.detailed:d.graph.overview
    leanKey=Object.hasOwn(d.graph.files,key)?key:defaultLean
  }
  else focusNode=Object.hasOwn(d.graph.concepts,key)?key:'dimension'
  document.title=(mode==='lean'?'Lean dependencies':'Research map')+' · TROIKA'
  space(graph)
}
function navigate(route){
  const [name,key]=route.split('/')
  const destination=spaceRoute(key||'dimension',name==='lean')
  if(location.hash===destination)render()
  else location.hash=destination
}
graph.addEventListener('click',ev=>{
 const a=ev.target.closest('[data-route]')
 if(a)navigate(a.dataset.route)
})
function openIndex(){
 const list=get('index').querySelector('details')
 if(list)list.open=true
 get('index').scrollIntoView({block:'start'})
}
window.addEventListener('hashchange',()=>{
  if(location.hash==='#index'){openIndex();return}
  if(location.hash==='#about')return
  render()
  if(graph.getBoundingClientRect().top<0)graph.scrollIntoView({block:'start'})
})
get('index').addEventListener('click',ev=>{
 const a=ev.target.closest('a[href^="#"]')
 if(a&&location.hash===a.getAttribute('href'))graph.scrollIntoView()
})
render()
if(location.hash==='#index')requestAnimationFrame(openIndex)
