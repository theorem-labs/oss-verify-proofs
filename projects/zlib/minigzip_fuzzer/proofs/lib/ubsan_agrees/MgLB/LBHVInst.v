(** * MgLB.LBHVInst — P2's handle interface at        's seam (MgLB/LBHVMg c43cb5e2): the four gz calls at [HVg]
      (       , 2026-11-03; H_NOMEM P2,         23:46Z item 3)

           's [HVg hbo Pf Y f := QIp (hbo f ++ Y) /\ (yok Y /\ Pf f)] at
    - [hboM := LBHandle.hbo ibl_M]: the handle's blocks with IRealS's inflate blocks (state, then window);
    - [PfM f := exists md, rw_mode md /\ forall g, f = Some g -> hshape iok_M md g]: a read or a write handle's shape.
    [HB_BND_M] is LBHandle's [hb_facts] (11 blocks, 1 MiB).  MgLB/LBHandle's [ybound] is [yok]'s text, so the two
    invariants convert ([HV_of_hinv] / [hinv_of_HV]).  Then MgLB/LBTop's four calls give:
    - [hv_gzopenM]: gzopen from [QIp Y] with [yok Y], for a path of at most 4096 bytes (the handle keeps a copy of the
      path; minigzip opens only OUT_NAME);
    - [hv_gzwriteM] / [hv_gzreadM]: keep [HVg Y];
    - [hv_gzcloseM]: ends at [QIp Y].
    [hv_iface_mg]:        's record (MgLB/LBRunMg's [HV_iface], seam r2: gzopen takes the path bound) at [HVg hboM PfM];
    [hvi_mg]: MgEq/MgCanonNM's premise HVI.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRead GzLib GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBInst LBHandle LBOpen LBInfl LBTop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBHarnessMg LBRunMg LBHVMg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation G := (gzst gptr GDS GISR).

Definition hboM : option G -> list (gptr * Z) := LBHandle.hbo ibl_M.
Definition PfM (f : option G) : Prop := exists md, rw_mode md /\ forall g, f = Some g -> hshape iok_M md g.

Lemma HB_BND_M : forall f, PfM f ->
  (length (hboM f) <= 24)%nat /\ Forall (fun xb => 0 <= snd xb) (hboM f) /\ szsumG (map gpz (hboM f)) <= 8388608.
Proof.
  intros [g|] (md & _ & SH); unfold hboM, LBHandle.hbo.
  - destruct (hb_facts ibl_M iok_M I_BND_M md g (SH g eq_refl)) as (A & B & C).
    split; [lia|]. split; [exact B| lia].
  - split; [cbn [length]; lia|]. split; [constructor| unfold szsumG; cbn [map fold_right]; lia].
Qed.

Section HVI.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation HV := (HVg hboM PfM).

Lemma HV_of_hinv : forall Y md f s mo, rw_mode md -> LBHandle.hinv ibl_M iok_M Y md f s mo -> HV Y f s mo.
Proof.
  intros Y md f s mo RW (H & YB & SH). split; [exact H|]. split; [exact YB|]. exists md. split; [exact RW| exact SH].
Qed.

Lemma hinv_of_HV : forall Y md f s mo, (forall g, f = Some g -> hshape iok_M md g) -> yok Y ->
  QIp (hboM f ++ Y) s mo -> LBHandle.hinv ibl_M iok_M Y md f s mo.
Proof. intros Y md f s mo SH YB H. split; [exact H|]. split; [exact YB| exact SH]. Qed.

Theorem hv_gzopenM : forall Y p m, yok Y -> zlen p <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen (gr_opsMg vsnprintf) p m)
    (fun r => match r with None => QIp Y | Some g => HV Y (Some g) end).
Proof.
  intros Y p m YB PL. eapply mspecLS_post; [apply mg_gzopen_LS; [exact YB| exact PL]|].
  intros [g|] s mo (md & RW & H).
  - exact (HV_of_hinv Y md (Some g) s mo RW H).
  - destruct H as (H & _). exact H.
Qed.

Theorem hv_gzwriteM : forall Y f buf len,
  mspecLS LBUDGET (HV Y f) (gzwrite (gr_opsMg vsnprintf) gfuel f buf len) (fun r => HV Y (fst r)).
Proof.
  intros Y f buf len. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET _ (QIp (hboM f ++ Y)) (yok Y /\ PfM f)). intros [YB (md & RW & SH)].
  eapply mspecLS_conseq; [apply (mg_gzwrite_LS vsnprintf gfuel Y md f buf len)| |].
  - intros s mo H. exact (hinv_of_HV Y md f s mo SH YB H).
  - intros r s mo H. exact (HV_of_hinv Y md (fst r) s mo RW H).
Qed.

Theorem hv_gzreadM : forall Y f len,
  mspecLS LBUDGET (HV Y f) (gzread (gr_opsMg vsnprintf) gfuel f len) (fun r => HV Y (fst (fst r))).
Proof.
  intros Y f len. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET _ (QIp (hboM f ++ Y)) (yok Y /\ PfM f)). intros [YB (md & RW & SH)].
  eapply mspecLS_conseq; [apply (mg_gzread_LS vsnprintf gfuel Y md f len)| |].
  - intros s mo H. exact (hinv_of_HV Y md f s mo SH YB H).
  - intros r s mo H. exact (HV_of_hinv Y md (fst (fst r)) s mo RW H).
Qed.

Theorem hv_gzcloseM : forall Y f,
  mspecLS LBUDGET (HV Y f) (gzclose (gr_opsMg vsnprintf) gfuel f) (fun _ => QIp Y).
Proof.
  intros Y f. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET _ (QIp (hboM f ++ Y)) (yok Y /\ PfM f)). intros [YB (md & RW & SH)].
  eapply mspecLS_pre; [apply (mg_gzclose_LS vsnprintf gfuel Y md f RW)|].
  intros s mo H. exact (hinv_of_HV Y md f s mo SH YB H).
Qed.

(**        's record at [HVg hboM PfM] (MgLB/LBHVMg's [HV_iface_of_HVg]). *)
Theorem hv_iface_mg : HV_iface vsnprintf gfuel (HVg hboM PfM).
Proof.
  apply (HV_iface_of_HVg hboM PfM HB_BND_M vsnprintf gfuel).
  - exact hv_gzopenM.
  - exact hv_gzwriteM.
  - exact hv_gzreadM.
  - exact hv_gzcloseM.
Qed.

End HVI.

(** P2: MgEq/MgCanonNM's premise HVI, at every ceiling. *)
Theorem hvi_mg : forall (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) (CE : Ceiling),
  exists HV, @HV_iface CE vsnprintf gfuel HV.
Proof. intros vsnprintf gfuel CE. exists (HVg hboM PfM). exact (hv_iface_mg vsnprintf gfuel). Qed.
