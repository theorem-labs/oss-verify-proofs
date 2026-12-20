(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_copyCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Import Spec Destination.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

Context {S : Type}.
Variable srepS : heap -> (N -> option (AsanCtrl.aptr * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> S -> Prop.
Variable blksS : S -> list N.
Variable keepS : S -> S -> Prop.
Variable cpy : zhooks zghost -> S -> SM zghost (result S).
Variable tk ent STK : Z.
Variable TRS : list (list Z).

#[local] Abbreviation entry := (@site (request S) ABase.alayout ABase.ablock).

Definition owners (s : entry) := LibRepA.bmapA (d_blocks (initial_world s)) (owned s).

Definition pre (site0 : entry) :=
  let r := regs site0 in let c := argument site0 in let i := logical c in
  let L := arena site0 in let RNG := range site0 in let d := initial_world site0 in
  let s := process site0 in let LB := blocks site0 in let LBL := owned site0 in
  let FK := frames site0 in let HA := handles site0 in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let status := fc r in
  let lo := low site0 in let pv := ptr site0 in let pd := destination c in
  let z := stream i in let st := initial i in let pdj := storage c in
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m /\
  AMalloc_iface.aresv_ok L RESV /\
  A_hookStmt.hook_ciA (AMalloc_iface.aci AI) /\
  LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + tk < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + STK <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) STK /\
  tp = Z_to_bv 64 RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
     (ABase.al_U L) /\
  In [ABase.AMALLOC_PC] (ABase.al_U L) /\
  Forall (fun t => In t (ABase.al_U L)) TRS /\
  srepS m (LibRepA.bmapA (d_blocks d) LBL) HA pv z st /\ 0 < pv /\
  (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) /\
  rw_cells psegsAUS m pd [CB 112 pdj] /\ pd mod 8 = 0 /\ 0 < pd /\ shz0 psegsAUS m pd 112 /\
  amem_rng pd 112 /\ AddrAUS.img_hi <= pd /\ (pd + 112 <= lo \/ bv_unsigned sp <= pd) /\
  (exists b, In b LB /\ ab3_addr b <= pd /\ pd + 112 <= ab3_addr b + ab3_size b) /\
  (forall a, pd <= a < pd + 112 ->
     ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (blksS st) a) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pd 112 /\ rng RNG (shadow_of pd) (Z.of_nat (nshz pd 112)) /\
  rng RNG pv 112 /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)).

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ owned s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := copyX (destination (argument s)).
Definition post (s : entry) (out : @response (result S)) :=
  let '(payload, st, rng, ms) := out in
  let c := argument s in let i := logical c in let r := regs s in
  copy_postA AI srepS blksS keepS tk STK
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (destination c) (stream i) (initial i)
    (mem r) payload st rng ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsAUS) r (Z_to_bv 64 ent)
    (Z_to_bv 64 (destination (argument s))) (Z_to_bv 64 (ptr s)) (x12 r) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, copy_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Definition concrete := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition image : layout S := Project.image logical concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics logical concrete (Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

Definition native := copy_call_stmtA AI RESV srepS blksS keepS cpy tk ent STK TRS.

Theorem lift : native -> Hooked.contract image (copy cpy).
Proof.
  intro H. apply Hooked.lift. intros site0 (Heap & Res & Hook & Blocks & Cells & Sched & Count & Ticks & Cfg &
      Ids & Inv & Rt & Stack & Atop & High & Floor & Top & Align & Shadow & Tp & Ra & Fc & Trace & Malloc &
      Traces & Rep & Pos & Source & Dst & Dal & Dpos & Sh & Addr & Hi & Gap & Block & Apart & Rstk & Sstk &
      Rimg & Simg & Rd & Sd & Rp & Sp).
  eapply H; [exact Heap| exact Res| exact Hook| exact Blocks| exact Cells| exact Sched| exact Count| exact
      Ticks| exact Cfg| exact Ids| exact Inv| exact Rt| exact Stack| exact Atop| exact High| exact Floor|
      exact Top| exact Align| exact Shadow| exact Tp| exact Ra| exact Fc| exact Trace| exact Malloc| exact
      Traces| exact Rep| exact Pos| exact Source| exact Dst| exact Dal| exact Dpos| exact Sh| exact Addr|
      exact Hi| exact Gap| exact Block| exact Apart| exact Rstk| exact Sstk| exact Rimg| exact Simg| exact Rd|
      exact Sd| exact Rp| exact Sp].
Qed.

#[local] Infix "&&&:" := conj (at level 80, right associativity).
Theorem lower : Hooked.contract image (copy cpy) -> native.
Proof.
  intro H. unfold native, copy_call_stmtA. intros until pdj. intros Heap Res Hook Blocks Cells Sched Count
      Ticks Cfg Ids Inv Rt Stack Atop High Floor Top Align Shadow Tp Ra Fc Trace Malloc Traces Rep Pos Source
      Dst Dal Dpos Sh Addr Hi Gap Block Apart Rstk Sstk Rimg Simg Rd Sd Rp Sp.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack L RNG d s LB LBL FK HA rs lo pv (locate (args st z) pd pdj))
    (Heap &&&: Res &&&: Hook &&&: Blocks &&&: Cells &&&: Sched &&&: Count &&&: Ticks &&&: Cfg &&&: Ids &&&:
      Inv &&&: Rt &&&: Stack &&&: Atop &&&: High &&&: Floor &&&: Top &&&: Align &&&: Shadow &&&: Tp &&&: Ra
      &&&: Fc &&&: Trace &&&: Malloc &&&: Traces &&&: Rep &&&: Pos &&&: Source &&&: Dst &&&: Dal &&&: Dpos
      &&&: Sh &&&: Addr &&&: Hi &&&: Gap &&&: Block &&&: Apart &&&: Rstk &&&: Sstk &&&: Rimg &&&: Simg &&&: Rd
      &&&: Sd &&&: Rp &&&: Sp))).
Qed.
End Shadow.
