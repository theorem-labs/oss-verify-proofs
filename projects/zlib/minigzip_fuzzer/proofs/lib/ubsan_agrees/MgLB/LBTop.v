(** * MgLB.LBTop — minigzip's four gz calls at the live budget, with the real inflate (       , 2026-11-03; H_NOMEM
      P2,         23:20Z item 3)

    The gz layer's generic lemmas (MgLB/LBOpen, LBRead, LBWrite, LBCore:        's GzLB, ported to minigzip's
    [gzopsMg]) at GzI/IRealS's inflate, whose six hypotheses MgLB/LBInfl proves.  At minigzip's record
    [gr_opsMg vsnprintf] (GzInst/GzOblMg) and the handle invariant [hinvM := LBHandle.hinv ibl_M iok_M]:
    - [mg_gzopen_LS]: gzopen from [QIp Y] gives a handle (or none) at [hinvM Y md] for a read or write mode [md];
    - [mg_gzwrite_LS] / [mg_gzread_LS]: one call keeps [hinvM Y md] (a call at the other mode returns at once);
    - [mg_gzclose_LS]: gzclose frees every block of the handle, leaving [QIp Y].
    These are the calls minigzip's harness (MgH/MgHarness) makes: gzopen, gzwrite, gzread, gzclose (gzerror reads the
    handle and allocates nothing).  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRead GzLib GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBInst LBHandle LBCore LBOpen LBInfl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require LBWrite LBRead.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Top.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation G := (gzst gptr GDS (istate gptr)).
Local Notation gopsI := (LBHandle.gops i_init2_M i_inflate_M i_reset_M i_end_M vsnprintf).
Local Notation hinvM := (LBHandle.hinv ibl_M iok_M).

(** The generic record at IRealS's inflate is minigzip's. *)
Lemma gopsI_mg : gopsI = gr_opsMg vsnprintf.
Proof. reflexivity. Qed.

(** The gz layer's cores at IRealS (LBCore), as LBRead / LBWrite / LBOpen take them. *)
Lemma mg_init_LS : forall Y (g : G), g_size g = 0 ->
  mspecLS LBUDGET (hinvM Y GZ_WRITE (Some g)) (gz_init gopsI g) (fun p => hinvM Y GZ_WRITE (Some (fst p))).
Proof. intros Y g Z0. eapply gz_init_LS; first [exact I_BND_M | exact Z0]. Qed.

Lemma mg_load_LS : forall Y (g : G) len,
  mspecLS LBUDGET (hinvM Y GZ_READ (Some g)) (gz_load gopsI gfuel g len) (fun r => hinvM Y GZ_READ (Some (fst (fst r)))).
Proof. intros Y g len. eapply gz_load_LS; first [exact I_BND_M]. Qed.

Lemma mg_avail_LS : forall Y (g : G),
  mspecLS LBUDGET (hinvM Y GZ_READ (Some g)) (gz_avail gopsI gfuel g) (fun r => hinvM Y GZ_READ (Some (fst r))).
Proof. intros Y g. eapply gz_avail_LS; first [exact I_BND_M]. Qed.

Lemma mg_look_LS : forall Y (g : G),
  mspecLS LBUDGET (hinvM Y GZ_READ (Some g)) (gz_look gopsI gfuel g) (fun r => hinvM Y GZ_READ (Some (fst r))).
Proof.
  intros Y g. eapply gz_look_LS; first [exact I_BND_M | exact I_INIT_M | exact I_RESET_M | exact I_RESET_OK_M].
Qed.

(** ** The four calls at minigzip's record *)

Theorem mg_gzopen_LS : forall Y path mode, ybound Y -> zlen path <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen (gr_opsMg vsnprintf) path mode)
    (fun r s mo => exists md, rw_mode md /\ hinvM Y md r s mo).
Proof. intros Y path mode YB PL. rewrite <- gopsI_mg. eapply gzopen_LS; first [exact I_BND_M | exact YB | exact PL]. Qed.

Theorem mg_gzwrite_LS : forall Y md f buf len,
  mspecLS LBUDGET (hinvM Y md f) (gzwrite (gr_opsMg vsnprintf) gfuel f buf len) (fun p => hinvM Y md (fst p)).
Proof.
  intros Y md f buf len. rewrite <- gopsI_mg.
  eapply LBWrite.gzwrite_LS; first [exact I_BND_M | exact mg_init_LS].
Qed.

Theorem mg_gzread_LS : forall Y md f len,
  mspecLS LBUDGET (hinvM Y md f) (gzread (gr_opsMg vsnprintf) gfuel f len) (fun r => hinvM Y md (fst (fst r))).
Proof.
  intros Y md f len. rewrite <- gopsI_mg.
  eapply LBRead.gzread_LS;
    first [exact I_BND_M | exact I_INFL_M | exact mg_load_LS | exact mg_avail_LS | exact mg_look_LS].
Qed.

Theorem mg_gzclose_LS : forall Y md f, rw_mode md ->
  mspecLS LBUDGET (hinvM Y md f) (gzclose (gr_opsMg vsnprintf) gfuel f) (fun _ => QIp Y).
Proof.
  intros Y md f RW. rewrite <- gopsI_mg.
  eapply gzclose_LS;
    first [ exact RW | exact I_BND_M | exact I_END_M
          | intros; eapply LBWrite.gz_seek_pending_hinv; first [exact I_BND_M | exact mg_init_LS]
          | intros; eapply LBWrite.gz_comp_hinv; first [exact I_BND_M | exact mg_init_LS] ].
Qed.

End Top.
