(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA ShadowWrA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Write Factor Channel Resource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Import Spec Client.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require ABI Buffer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.

#[local] Abbreviation triple := (AsanCtrl.aptr * Z * Z)%type.
Record site := pack {
  arena : ABase.alayout; range : footprint; allocator : AsanCtrl.astate;
  blocks : list triple; frames : list ABase.ablock; owners : N -> option triple;
  regs : registers; low : Z; stream_at : Z; state_at : Z; window_at : Z;
  context_at : Z; input_at : Z; next_in : Z; prefix : list byte; suffix : list byte;
  padding : word; argument : @request ZArmsGen.ib_inst ZArmsGen.ib_outst
}.

Definition pre (s : site) :=
  let r := regs s in let m := mem r in let sp := x2 r in let tp := x4 r in let ra := x1 r in
  let LB := blocks s in let lo := low s in let pv := stream_at s in let S := state_at s in
  let w := window_at s in let cp := context_at s in let inp := input_at s in let pad := padding s in
  let ist := initial (argument s) in
  let L := arena s in let RNG := range s in let ms := allocator s in
  let FK := frames s in let BM := owners s in
  let status := fc r in let nin := next_in s in let j1 := prefix s in let j2 := suffix s in
  let i := argument s in let win := window i in let in_null := null_input i in
  let bytes := pending i in let ic := reader i in let oc := writer i in
  brep_infA m BM S w ist /\
  (forall b blk, In b (LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk LB) /\
  AMalloc_iface.AHEAP AI L RNG ms (map to_ablock LB ++ FK) m /\
  uar_on psegsAUS m /\
  shbase_ok psegsAUS m /\
  FrameOccA.sm_free L (map to_ablock LB ++ FK) 0 /\
  mem_inv psegsAUS m /\
  RtCellsA.rt_cellsA m /\
  (forall x : word, AddrAUS.seg0_lo <= bv_unsigned x < AddrAUS.seg1_hi -> m x = None) /\
  stk psegsAUS m lo (bv_unsigned sp) /\
  ATOP + 4096 <= lo /\
  HIGHMEM_LO <= lo /\
  lo + IB_STACK_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\
  bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) IB_STACK_A /\
  stk_shw psegsAUS m (bv_unsigned sp) IB_STACK_A /\
  tp = Z_to_bv 64 RATP_A /\
  bv_unsigned ra mod 2 = 0 /\
  frm0 status /\
  rw_cells psegsAUS m pv (zstrm_back_in_cellsA nin (zlength bytes) j1 S j2) /\
  0 < pv /\
  pv mod 8 = 0 /\
  shz0 psegsAUS m pv ZSTRM_SIZE_BA /\
  amem_rng pv ZSTRM_SIZE_BA /\
  AddrAUS.img_hi <= pv /\
  (pv + ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) /\
  in_heap_listA (map to_ablock LB ++ FK) pv ZSTRM_SIZE_BA /\
  (in_null = true <-> nin = 0) /\
  (in_null = true -> bytes = []) /\
  (in_null = false -> fst ic = true) /\
  (in_null = false -> bytes_at psegsAUS m nin (to_bytes bytes) /\ 0 < nin) /\
  (in_null = false -> 0 < zlength bytes ->
     shz psegsAUS m nin (zlength bytes) /\ Callee6a.asan_win m nin (zlength bytes) /\ amem_rng nin (zlength bytes)
     /\ AddrAUS.img_hi <= nin /\ in_heap_listA (map to_ablock LB ++ FK) nin (zlength bytes)) /\
  zlength bytes < 2^31 /\
  Forall (fun b => 0 <= b < 256) bytes /\
  ib_in_nA bytes ic < 2^31 /\
  zlength (snd ic) < 2^31 /\
  rw_cells psegsAUS m w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice win 0 WIN_A))] /\
  0 < w /\
  w mod 8 = 0 /\
  (exists b, In b LB /\ ab3_addr b <= w /\ w + WIN_A <= ab3_addr b + ab3_size b) /\
  shz psegsAUS m w WIN_A /\
  Callee6a.asan_win m w WIN_A /\
  amem_rng w WIN_A /\
  AddrAUS.img_hi <= w /\
  0 < is_wsize ist <= WIN_A /\
  arr_len win = WIN_A /\
  (forall j, 0 <= arr_get win j < 256) /\
  is_wnext ist = 0 /\
  is_sane ist = 1 /\
  rw_cells psegsAUS m cp (ibctx_cellsA inp ic oc pad) /\
  0 < cp /\
  cp mod 8 = 0 /\
  shz0 psegsAUS m cp IBC_SIZE_A /\
  amem_rng cp IBC_SIZE_A /\
  AddrAUS.img_hi <= cp /\
  (cp + IBC_SIZE_A <= lo \/ bv_unsigned sp <= cp) /\
  in_heap_listA (map to_ablock LB ++ FK) cp IBC_SIZE_A /\
  ibctx_okA ic oc /\
  bytes_at psegsAUS m inp (to_bytes (snd ic)) /\
  0 < inp /\
  (0 < zlength (snd ic) ->
     shz psegsAUS m inp (zlength (snd ic)) /\ Callee6a.asan_win m inp (zlength (snd ic)) /\ amem_rng inp (zlength (snd ic))
     /\ AddrAUS.img_hi <= inp /\ in_heap_listA (map to_ablock LB ++ FK) inp (zlength (snd ic))) /\
  (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) /\
  inp + zlength (snd ic) < 2^47 /\
  amem_rng inp (zlength (snd ic)) /\
  amem_rng nin (zlength bytes) /\
  (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^47) /\
  ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc /\
  (pv + ZSTRM_SIZE_BA <= cp \/ cp + IBC_SIZE_A <= pv) /\
  (pv + ZSTRM_SIZE_BA <= w \/ w + WIN_A <= pv) /\
  (cp + IBC_SIZE_A <= w \/ w + WIN_A <= cp) /\
  (forall a, LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a ->
     ~ LibRepA.fp_strmA pv a /\ ~ (cp <= a < cp + IBC_SIZE_A) /\ ~ (w <= a < w + WIN_A)) /\
  (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbXA BM pv cp w ist a) /\
  (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbXA BM pv cp w ist a) /\
  (zlength (snd ic) = 0 -> ~ zbXA BM pv cp w ist inp) /\
  (in_null = false -> bytes = [] -> ~ zbXA BM pv cp w ist nin) /\
  shz0 psegsAUS m IB_LENFIX_A 2048 /\
  shz0 psegsAUS m IB_DISTFIX_A 128 /\
  shz psegsAUS m IB_ORDER_A 38 /\
  shz psegsAUS m AddrAUS.d_inflate_table__lbase 62 /\
  shz psegsAUS m AddrAUS.d_inflate_table__lext 62 /\
  shz0 psegsAUS m AddrAUS.d_inflate_table__dbase 64 /\
  shz0 psegsAUS m AddrAUS.d_inflate_table__dext 64 /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  AFake_iface.afake_rng L RNG /\
  ABase.ablk (ABase.al_fake L)
    (ABase.al_fake L + AFake_iface.FAKESZ) /\
  (S + ISTATE_SIZE_A <= ABase.al_fake L
   \/ ABase.al_fake L + AFake_iface.FAKESZ <= S) /\
  rng RNG pv ZSTRM_SIZE_BA /\
  rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_BA)) /\
  rng RNG cp IBC_SIZE_A /\
  rng RNG (shadow_of cp) (Z.of_nat (nshz cp IBC_SIZE_A)) /\
  rng RNG S ISTATE_SIZE_A /\
  rng RNG (shadow_of S) (Z.of_nat (nshz S ISTATE_SIZE_A)) /\
  rng RNG w WIN_A /\
  rng RNG (shadow_of w) (Z.of_nat (nshz w WIN_A)) /\
  win_shA RNG w WIN_A /\
  (0 < zlength (snd ic) ->
     rng RNG inp (zlength (snd ic)) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength (snd ic))))
     /\ win_shA RNG inp (zlength (snd ic))) /\
  (in_null = false -> 0 < zlength bytes ->
     rng RNG nin (zlength bytes) /\ rng RNG (shadow_of nin) (Z.of_nat (nshz nin (zlength bytes)))
     /\ win_shA RNG nin (zlength bytes)) /\
  in_fake_listA FK pv ZSTRM_SIZE_BA /\
  in_fake_listA FK cp IBC_SIZE_A /\
  (w + WIN_A <= ABase.al_fake L
   \/ ABase.al_fake L + AFake_iface.FAKESZ <= w) /\
  (0 < zlength (snd ic) ->
     inp + zlength (snd ic) <= ABase.al_fake L
     \/ ABase.al_fake L + AFake_iface.FAKESZ <= inp) /\
  (in_null = false -> 0 < zlength bytes ->
     nin + zlength bytes <= ABase.al_fake L
     \/ ABase.al_fake L + AFake_iface.FAKESZ <= nin).

Definition clients s := AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
  (map to_ablock (blocks s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes s := zbXA (owners s) (stream_at s) (context_at s) (window_at s) (initial (argument s)).
Definition post (s : site) (res : @result ZArmsGen.ib_inst ZArmsGen.ib_outst) (ms' : machine_state) :=
  let r := regs s in let m := mem r in let sp := x2 r in let tp := x4 r in let ra := x1 r in
  let LB := blocks s in let lo := low s in let pv := stream_at s in let S := state_at s in
  let w := window_at s in let cp := context_at s in let inp := input_at s in let pad := padding s in
  let ist := initial (argument s) in
  let L := arena s in let RNG := range s in let ms := allocator s in
  let FK := frames s in let BM := owners s in
  ib_postA AI ra sp (x3 r) tp (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) L RNG ms LB FK BM lo pv S w cp inp pad ist m res ms'.

Definition execute s Q :=
  evtF psegsAUS (range s) Q (ABI.start (seg_rom psegsAUS) (regs s)
    (Z_to_bv 64 A_INFLATEBACK) (Z_to_bv 64 (stream_at s)) (Z_to_bv 64 A_IB_IN)
    (Z_to_bv 64 (context_at s)) (Z_to_bv 64 A_IB_OUT) (Z_to_bv 64 (context_at s))).

Definition abi : Operation.layout (@request ZArmsGen.ib_inst ZArmsGen.ib_outst)
    (@result ZArmsGen.ib_inst ZArmsGen.ib_outst).
Proof.
  refine {| Operation.context := site; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun s => Preserve.footprint (clients s) (writes s);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros s P Q. apply evtF_mono.
  - intros s res ms Post. unfold post, ib_postA in Post.
    cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. Direct.frame_client.
Defined.

Definition window_bytes s win :=
  Channel.space psegsAUS (window_at s) WIN_A (to_bytes (arr_slice win 0 WIN_A)).

Definition supplied s :=
  let i := argument s in
  Buffer.supply (Buffer.shadow psegsAUS
      (fun p n => amem_rng p n /\ AddrAUS.img_hi <= p /\
        in_heap_listA (map to_ablock (blocks s) ++ frames s) p n))
    (window_bytes s (window i)) (Buffer.monitor psegsAUS (window_at s) WIN_A eq_refl)
    (input_at s) (snd (reader i)) (next_in s) (pending i) (null_input i = false).

Definition image : @layout ZArmsGen.ib_inst ZArmsGen.ib_outst.
Proof.
  refine (Write.bind _ _ abi supplied (fun s v => window_bytes s (InfBack.ibr_win v)) _ _ _).
  - intro s.
    let w := constr:(window_at s) in
    let m := constr:(mem (regs s)) in
    let inp := constr:(input_at s) in
    let nin := constr:(next_in s) in
    let xs := constr:(snd (reader (argument s))) in
    let ys := constr:(pending (argument s)) in
    let test := constr:(null_input (argument s) = false) in
    let P := eval cbv beta iota zeta delta [pre ibctx_okA] in (pre s) in
    let A := constr:(
      rw_cells psegsAUS m w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice (window (argument s)) 0 WIN_A))] /\
      bytes_at psegsAUS m inp (to_bytes xs) /\ Forall (fun b => 0 <= b < 256) xs /\
      (test -> bytes_at psegsAUS m nin (to_bytes ys) /\ 0 < nin) /\
      Forall (fun b => 0 <= b < 256) ys /\
      (shz psegsAUS m w WIN_A /\ Callee6a.asan_win m w WIN_A) /\
       (0 < zlength xs ->
         shz psegsAUS m inp (zlength xs) /\ Callee6a.asan_win m inp (zlength xs) /\
         amem_rng inp (zlength xs) /\ AddrAUS.img_hi <= inp /\
         in_heap_listA (map to_ablock (blocks s) ++ frames s) inp (zlength xs)) /\
       (test -> 0 < zlength ys ->
         shz psegsAUS m nin (zlength ys) /\ Callee6a.asan_win m nin (zlength ys) /\
         amem_rng nin (zlength ys) /\ AddrAUS.img_hi <= nin /\
         in_heap_listA (map to_ablock (blocks s) ++ frames s) nin (zlength ys))) in
    let fact := constr:(ltac:(Factor.gather) : Factor.factor P A) in
    exact (Buffer.split fact).
  - intros s v ms H. change (post s v ms) in H.
    unfold post, ib_postA in H. cbn beta iota zeta in H.
    Operation.expose_memory H ms.
    assumption.
  - intros s v a H. exact (or_introl H).
Defined.

#[local] Abbreviation native := (inflateBack_stmtA AI).

Theorem lift : native -> contract image.
Proof.
  intros Run. apply Write.lift. intros s Valid.
  change (execute s (post s (model (argument s)))).
  unfold execute. unfold native in Run. apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until oc.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H (pack L RNG ms LB FK BM rs
        lo pv S w cp inp nin j1 j2 pad (input ist win in_null bytes ic oc))
        facts))).
Qed.
End Shadow.
