(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem FP Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_ighStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Write Factor Resource Cells32 Conditional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Field.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Combined.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
Open Scope Z_scope.

Section Header.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.

Record invocation := issue {
  base : site; arena : ABase.alayout; process : PStateA;
  blocks : list (AsanCtrl.aptr * Z * Z); frames : list ABase.ablock;
  address : Z; key : Z; data : gz_header; old_done : word
}.
Definition argument i := args (state (base i)) (key i) (data i).
Definition ready i :=
  let b := base i in let r := regs b in let m := mem r in
  let L := arena i in let RNG := range b in let s := process i in
  let LB := blocks i in let FK := frames i in let Lm := owners b in let HA := handles b in
  let sp := x2 r in let lo := low b in let pv := ptr b in let z := stream b in let ist := state b in
  let hid := key i in let hp := address i in let dn := old_done i in
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock LB ++ FK) m /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + IGH_STACK_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) IGH_STACK_A /\
  x4 r = Z_to_bv 64 RATP_A /\ bv_unsigned (x1 r) mod 2 = 0 /\ frm0 (fc r) /\
  ZiRepA.srep_infA m Lm HA pv z ist /\
  (forall b blk, Lm b = Some blk -> In blk LB) /\
  (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) /\
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) /\
  0 < hid /\ HA hid = Some hp /\ 0 < hp /\
  hp mod 8 = 0 /\
  rw_cells psegsAUS m (hp + 72) [C4 dn] /\ u8ro psegsAUS m (shadow_of (hp + 72)) [Z_to_bv 8 0] /\
  amem_rng (hp + 72) 4 /\ AddrAUS.img_hi <= hp + 72 /\ (hp + 76 <= lo \/ bv_unsigned sp <= hp + 72) /\
  (exists b, In b LB /\ ab3_addr b <= hp /\ hp + 80 <= ab3_addr b + ab3_size b) /\
  (forall a, hp + 72 <= a < hp + 76 -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pv 112 /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) /\
  (forall a, LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a -> rng RNG a 1 /\ rng RNG (shadow_of a) 1) /\
  rng RNG (hp + 72) 4 /\ rng RNG (shadow_of (hp + 72)) 1.

Definition client i :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (map to_ablock (blocks i) ++ frames i)
    (bv_unsigned (x2 (regs (base i)))).
Definition writes i := let b := base i in ighX (owners b) (ptr b) (state b) (address i).
Definition post i (out : result) ms :=
  let '(next, v, h) := out in let b := base i in let r := regs b in let sp := x2 r in
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fr' : bvmap 5 word) (fc' : bv 32) (m' : heap),
    ms = MS (mkR (x1 r) sp (x3 r) (x4 r) t0 t1 t2 (x8 r) (x9 r) (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7
      (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) t3 t4 t5 t6)
      fr' (ret_pc (x1 r)) fc' None m' (seg_rom psegsAUS) /\
    frm0 fc' /\
    AMalloc_iface.AHEAP AI (arena i) (range b) (psa_m (process i)) (map to_ablock (blocks i) ++ frames i) m' /\
    mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAUS m' (low b) (bv_unsigned sp) /\
    stk_shz0 psegsAUS m' (bv_unsigned sp) IGH_STACK_A /\
    (forall a, 0 <= a < 2^64 -> client i a -> ~ writes i a ->
       m' (wa a) = mem r (wa a) /\ (wview psegsAUS (mem r) (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) /\
    -2^31 <= v < 2^31 /\
    ZiRepA.srep_infA m' (owners b) (handles b) (ptr b) (stream b) next /\
    LibRepA.inf_blksA next = LibRepA.inf_blksA (state b) /\
    (v = Z_OK -> rw_cells psegsAUS m' (address i + 72) [C4 (Z_to_bv 64 (gzh_done h))]) /\
    (v <> Z_OK -> h = data i /\ rw_cells psegsAUS m' (address i + 72) [C4 (old_done i)]).

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base argument
    (fun i => Backend.start1 backend A_INFLATEGETHEADER (base i) (address i))
    (fun i => Preserve.footprint (client i) (writes i)) ready post _).
  intros i [[next v] h] ms Post. unfold post in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> client i a -> _ |- _ => exact (proj1 (H a B C W)) end.
Defined.

Definition place i := address i + 72.
Definition supplied i := Resource.Build_resource
  (Cells32.at32 psegsAUS (place i) (old_done i))
  (Field.shadow psegsAUS (shadow_of (place i))).

Definition returned_done i (out : result) :=
  if snd (fst out) =? Z_OK then Z_to_bv 64 (gzh_done (snd out)) else old_done i.

Definition image : layout.
Proof.
  refine (Write.bind _ _ abi supplied
    (fun i v => Cells32.at32 psegsAUS (place i) (returned_done i v)) _ _ _).
  - intro i. let m := constr:(mem (regs (base i))) in
    let a := constr:(address i + 72) in
    let P := eval cbv beta iota zeta delta [ready] in (ready i) in
    let A := constr:(rw_cells psegsAUS m a [C4 (old_done i)] /\
      u8ro psegsAUS m (shadow_of a) [Z_to_bv 8 0]) in
    exact (ltac:(Factor.gather) : Factor.factor P A).
  - intros i [[next v] h] ms H. change (post i (next,v,h) ms) in H.
    unfold post in H. cbn beta iota zeta in H. Operation.expose_memory H ms.
    unfold returned_done. cbn [fst snd]. destruct (Z.eqb_spec v Z_OK) as [e|n].
    + match goal with F : v = Z_OK -> _ |- _ => exact (F e) end.
    + exact (proj2 (H n)).
  - intros i v x A. exact A.
Defined.

Theorem lift : inflateGetHeader_stmtA AI -> contract image.
Proof.
  intro H. apply Write.lift.
  intros i (Heap & Inv & Rt & Stack & Top & High & Size & Max & Align & Sh & T & Ra & Fc & Rep & Mapped &
    Alloc & Apart & Id & Map & Pos &
    Aligned &
    Done & Zero & Mem & Img & Gap & Live & Disj & RS & RSS & RI & RIS &
    RP & RPS & RB & RH & RHS).
  eapply H; [exact Heap | exact Inv | exact Rt | exact Stack | exact Top | exact High | exact Size | exact
    Max | exact Align | exact Sh | exact T | exact Ra | exact Fc | exact Rep | exact Mapped | exact Alloc
    | exact Apart | exact Id | exact Map | exact Pos |
    exact Aligned |
    exact Done | exact Zero | exact Mem | exact Img |
    exact Gap | exact Live | exact Disj | exact RS | exact RSS | exact RI | exact RIS | exact RP | exact
    RPS | exact RB | exact RH | exact RHS].
Qed.

Theorem lower : contract image -> inflateGetHeader_stmtA AI.
Proof.
  intro H. intros until dn.
  intros Heap Inv Rt Stack Top High Size Max Align Sh T Ra Fc Rep Mapped Alloc Apart Id Map Pos
    Aligned
    Done Zero
    Mem Img Gap Live Disj RS RSS RI RIS RP RPS RB RH RHS.
  Leaf.with_registers ltac:(fun rs tag k =>
    refine (Write.lower _ _ H (issue (pack RNG Lm HA rs lo pv z ist) L s LB FK hp hid h dn) _)).
  repeat first [assumption | exact I | split].
Qed.
End Header.
