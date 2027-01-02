(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AddrUS DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Write Factor Channel Resource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zib_libDUSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Import Spec Client.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require ABI Buffer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.

#[local] Abbreviation prelro := ArmStmtSU.prelro_cells0.
Record site := pack {
  process : PState; blocks : list block; owners : N -> option block; err : word; aux : Z;
  regs : registers; low : Z; stream_at : Z; state_at : Z; window_at : Z;
  context_at : Z; input_at : Z; next_in : Z; prefix : list byte; suffix : list byte;
  padding : word; argument : @request ZArmsGen.ib_inst ZArmsGen.ib_outst
}.

Definition pre (s : site) :=
  let r := regs s in let m := mem r in let sp := x2 r in let tp := x4 r in let ra := x1 r in
  let LB := blocks s in let lo := low s in let pv := stream_at s in let S := state_at s in
  let w := window_at s in let cp := context_at s in let inp := input_at s in let pad := padding s in
  let ist := initial (argument s) in
  let L := owners s in let st := process s in let ab := aux s in let errv := err s in
  let status := fc r in let nin := next_in s in let j1 := prefix s in let j2 := suffix s in
  let i := argument s in let win := window i in let in_null := null_input i in
  let bytes := pending i in let ic := reader i in let oc := writer i in
  brep_infU m L S w ist /\
  ZRepU.grant_at L (is_self_blk ist) S ISTATE_SIZE /\
  (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) /\
  RHEAP st LB m /\
  rw_cells psegsUS m RERRNO [C4 errv] /\
  rauxv_ok m ab /\
  mem_inv psegsUS m /\
  stk psegsUS m lo (bv_unsigned sp) /\
  ATOP <= lo /\
  lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp /\
  bv_unsigned sp <= ab /\
  ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\
  tp = Z_to_bv 64 RATP /\
  bv_unsigned ra mod 2 = 0 /\
  frm0 status /\
  0 < pv /\
  pv mod 8 = 0 /\
  pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 /\
  bv_unsigned sp <= pv /\
  pv + ZiStmtDU.ZSTRM_SIZE' <= ab /\
  rw_cells psegsUS m pv (zstrm_back_in_cells nin (zlength bytes) j1 S j2) /\
  (in_null = true <-> nin = 0) /\
  (in_null = true -> bytes = []) /\
  (in_null = false -> fst ic = true) /\
  (in_null = false -> bytes_at psegsUS m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) /\
  zlength bytes < 2^32 /\
  Forall (fun b => 0 <= b < 256) bytes /\
  ib_in_n bytes ic < 2^31 /\
  zlength (snd ic) < 2^31 /\
  rw_cells psegsUS m w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice win 0 WIN_U))] /\
  0 < w /\
  w + WIN_U <= 2^64 /\
  (exists b, In b LB /\ blk_addr b <= w /\ w + WIN_U <= blk_addr b + blk_size b) /\
  0 < is_wsize ist <= WIN_U /\
  arr_len win = WIN_U /\
  (forall j, 0 <= arr_get win j < 256) /\
  is_wnext ist = 0 /\
  is_sane ist = 1 /\
  rw_cells psegsUS m cp (ibctx_cells inp ic oc pad) /\
  0 < cp /\
  cp mod 8 = 0 /\
  cp + IBC_SIZE <= 2^64 /\
  bv_unsigned sp <= cp /\
  cp + IBC_SIZE <= ab /\
  ibctx_ok ic oc /\
  bytes_at psegsUS m inp (to_bytes (snd ic)) /\
  0 < inp /\
  inp + zlength (snd ic) <= 2^64 /\
  (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) /\
  inp + zlength (snd ic) < 2^63 /\
  (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) /\
  ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc /\
  (pv + ZiStmtDU.ZSTRM_SIZE' <= cp \/ cp + IBC_SIZE <= pv) /\
  (pv + ZiStmtDU.ZSTRM_SIZE' <= w \/ w + WIN_U <= pv) /\
  (cp + IBC_SIZE <= w \/ w + WIN_U <= cp) /\
  (forall a, fp_blks L (inf_blks ist) a -> ~ fp_strm pv a /\ ~ (cp <= a < cp + IBC_SIZE) /\ ~ (w <= a < w + WIN_U)) /\
  (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbX L pv cp w ist a) /\
  (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbX L pv cp w ist a) /\
  (zlength (snd ic) = 0 -> ~ zbX L pv cp w ist inp) /\
  (in_null = false -> bytes = [] -> ~ zbX L pv cp w ist nin) /\
  prelro m.

Definition clients s := rclient_addr (blocks s) (bv_unsigned (x2 (regs s))).
Definition writes s := zbX (owners s) (stream_at s) (context_at s) (window_at s) (initial (argument s)).
Definition post (s : site) (res : @result ZArmsGen.ib_inst ZArmsGen.ib_outst) (ms' : machine_state) :=
  let r := regs s in let m := mem r in let sp := x2 r in let tp := x4 r in let ra := x1 r in
  let LB := blocks s in let lo := low s in let pv := stream_at s in let S := state_at s in
  let w := window_at s in let cp := context_at s in let inp := input_at s in let pad := padding s in
  let ist := initial (argument s) in
  let L := owners s in let st := process s in let ab := aux s in let errv := err s in
  let F := fr r in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : heap) (j1' j2' : list byte),
  ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc' None m' (seg_rom psegsUS)
  /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
  /\ RHEAP st LB m' /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
  /\ rpres LB (bv_unsigned sp) (zbX L pv cp w ist) m m'
  /\ rw_cells psegsUS m' pv (zstrm_back_cells j1' S j2')
  /\ rw_cells psegsUS m' w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_U))]
  /\ rw_cells psegsUS m' cp (ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
  /\ ibout_rng (InfBack.ibr_outs res)
  /\ arr_len (InfBack.ibr_win res) = WIN_U /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256).

Definition execute s Q :=
  evt psegsUS Q (ABI.start (seg_rom psegsUS) (regs s)
    (Z_to_bv 64 U_INFLATEBACK) (Z_to_bv 64 (stream_at s)) (Z_to_bv 64 U_IB_IN)
    (Z_to_bv 64 (context_at s)) (Z_to_bv 64 U_IB_OUT) (Z_to_bv 64 (context_at s))).

Definition abi : Operation.layout (@request ZArmsGen.ib_inst ZArmsGen.ib_outst)
    (@result ZArmsGen.ib_inst ZArmsGen.ib_outst).
Proof.
  refine {| Operation.context := site; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun s => Preserve.footprint (clients s) (writes s);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros s P Q. apply evt_mono.
  - intros s res ms Post. unfold post in Post.
    cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. Direct.frame_client.
Defined.

Definition window_bytes s win :=
  Channel.space psegsUS (window_at s) WIN_U (to_bytes (arr_slice win 0 WIN_U)).

Definition supplied s :=
  let i := argument s in
  Buffer.supply (Resource.direct (seg_rom psegsUS))
    (window_bytes s (window i)) emp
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
    let P := eval cbv beta iota zeta delta [pre ibctx_ok] in (pre s) in
    let A := constr:(
      rw_cells psegsUS m w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice (window (argument s)) 0 WIN_U))] /\
      bytes_at psegsUS m inp (to_bytes xs) /\ Forall (fun b => 0 <= b < 256) xs /\
      (test -> bytes_at psegsUS m nin (to_bytes ys) /\ 0 < nin /\ nin + zlength ys <= 2^64) /\
      Forall (fun b => 0 <= b < 256) ys) in
    let fact := constr:(ltac:(Factor.gather) : Factor.factor P A) in
    exact (Buffer.direct fact).
  - intros s v ms H. change (post s v ms) in H.
    unfold post in H. cbn beta iota zeta in H.
    Operation.expose_memory H ms.
    assumption.
  - intros s v a H. exact (or_introl H).
Defined.

#[local] Abbreviation native := (inflateBack_stmtSU brep_infU).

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
      exact (Write.lower _ _ H (pack st LB L errv ab rs
        lo pv S w cp inp nin j1 j2 pad (input ist win in_null bytes ic oc))
        facts))).
Qed.
End Direct.
