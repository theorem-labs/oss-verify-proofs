(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA
  GzipReadFileErrorWalkA GzipReadFileAgainWalkA GzipReadPrefixUpdateA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module W := GzipReadFileErrorWalkA.
Module A := GzipReadFileAgainWalkA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc offset := (AddrAS.f_gz_read+offset).

Section Failure.
Variables (p E err r got sp lo:Z) (R:footprint) (j0:list byte)
  (lr s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation saved := (GzipReadFileEntryA.grd_spill3A j0 p E ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 lr).
Local Notation ready m := (F.grd_st_preA p m R sp lo saved).
Definition reports := negb (err=?11) || (got=?0).
Theorem route m link gp tp t0 t1 t2 v2 dest v4 left total a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  ready m -> GzipReadFileEntryA.grd_errnoA p E m R sp -> rw_cells psegsAS m E [C4 (wz err)] ->
  rw_cells psegsAS m (p+76) [C4 (wz 0)] -> 0<=err<2^31 -> -2^31<=r<0 -> 0<=got<2^31 ->
  evtF psegsAS R (fun ms=>exists b1 mf,
    ms=F.grd_ms2A (if reports then AddrAS.f___interceptor_trampoline_strerror else pc 1000)
      p v2 dest v4 left total (wz got) (if reports then wz (pc 1556) else link) gp tp t0 t1 t2
      (wz (if reports then err else 0)) b1 (wz E) (wz (shadow_of E)) a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf sp /\
    rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] /\ ready mf /\
    munch (if err=?11 then [(p+76,p+80)] else []) m mf /\ wmono psegsAS m mf)
    (F.grd_ms2A (pc 1308) p v2 dest v4 left total (wz got) link gp tp t0 t1 t2
      (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m sp).
Proof.
  intros entry earea ecell flag width negative count.
  eapply evtF_cut;[eapply W.gz_read_read_fail_walkA;[exact (proj1 (proj2 entry))|exact negative]|].
  intros ms ->. assert (checked:W.grd_err_preA p E err m R sp lo saved) by (exact (conj width (conj ecell (conj earea entry)))).
  unfold reports. destruct (Z.eqb_spec err 11) as [->|other].
  - cbn [negb orb]. destruct (Z.eqb_spec got 0) as [->|partial].
    + eapply evtF_mono;[eapply A.gz_read_err_again0_walkA;[exact checked|exact flag]|].
      intros ms (b1 & mf & -> & raised & changed & post).
      exists b1,mf. split;[reflexivity|]. split;[exact raised|]. split;[|exact (conj changed (proj2 (proj2 (proj2 post))))].
      eapply GzipReadPrefixUpdateA.frame;[exact entry|exact post|exact changed|intros x off;cbn [outside];intuition lia].
    + eapply evtF_mono;[eapply A.gz_read_err_again_walkA;[exact checked|exact flag|lia]|].
      intros ms (mf & -> & raised & changed & post).
      exists (wz 1),mf. split;[reflexivity|]. split;[exact raised|]. split;[|exact (conj changed (proj2 (proj2 (proj2 post))))].
      eapply GzipReadPrefixUpdateA.frame;[exact entry|exact post|exact changed|intros x off;cbn [outside];intuition lia].
  - cbn [negb orb]. eapply evtF_mono;[eapply W.gz_read_err_other_walkA;[exact checked|exact other]|].
    intros ms (b1 & ->). exists b1,m. exact (conj eq_refl (conj flag (conj entry (conj (munch_refl _ m) (wmono_refl _ m))))).
Qed.
End Failure.
