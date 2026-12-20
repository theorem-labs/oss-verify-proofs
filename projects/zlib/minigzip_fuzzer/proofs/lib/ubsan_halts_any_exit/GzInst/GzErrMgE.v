(** * GzInst.GzErrMgE — gzerror on a write handle that may have failed, at minigzip's instance (       , minigzip
      S1, 2026-11-03)

    minigzip's gz_compress calls gzerror(out, &err) after a gzwrite that returned less than len, on the handle
    GzWriteApiE's [rerrE] leaves: at [wfin] (live, or a stream a Z_FINISH call finished before its write-out
    failed).  [gwE_gzerror] is GzR/PLeafGE's [gzerror_okH] at the instance, taken twice (at GzModelsRS's stream
    relation for the live handle, at "some flag" for [gzf_e]'s), for any handle with nothing of the caller's pending
    ([src_ok]: the errnum cell is the caller's, the handle's memory is then the gz layer's own).  The handle comes back
    at [wfin] as it was.  [werr]'s [src_err] allows a caller buffer still pending (gz_write's large branch after a
    failed round: zlib 1.3.1, CVE-2026-85091, patch 05); that handle is not covered here (GzWriteApiE's [wpre] /
    [wclose_ok] exclude it too: persist-2045's open case). NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg GzOblMgK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PLeafGE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** "Some flag": the stream relation [gzf_e]'s handles carry. *)
Definition gr_zrdE : bool -> mem -> Z -> GDS -> Prop := fun _ m0 S d => exists b, gr_zrd b m0 S d.

(** Nothing of the caller's pending. *)
Definition src_okf (f : option (gzst gptr GDS GISR)) : Prop := forall g, f = Some g -> src_ok g.

Section ErrMgE.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation stack_of := (gzio_stack_of gr_csMg gr_xs).

(** [gz_post] at a weaker result predicate (GzP/GzRewindPG's [gz_post_mono], at the W env). *)
Lemma gz_post_monoE : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : gcl)
    (s : GSt) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R R' : A -> GSt -> mem -> word -> Prop) (r : A) (s' : GSt) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post psegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post psegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Lemma grE_zrdE_keep : zrd_keep_law psegs gaddr gr_zrdE gr_dblocks.
Proof. intros b m m' S d [b0 H] K. exists b0. exact (grW_zrd_keeps b0 m m' S d H K). Qed.

Lemma grE_zrdE_frame : forall b W m m' S d, gr_zrdE b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) ->
  gr_zrdE b m' S d.
Proof. intros b W m m' S d [b0 H] MU WM D1 D2. exists b0. exact (grW_zrd_frame b0 W m m' S d H MU WM D1 D2). Qed.

(** PLeafGE's [client_write] at [src_okf], for a stream relation [zr] that a write outside the gz footprint keeps
    (GzOblMg's [grM_client_write], whose [api_okG] it used only for [src_ok]). *)
Lemma grE_client_write : forall (zr : bool -> mem -> Z -> GDS -> Prop),
  zrd_keep_law psegs gaddr zr gr_dblocks ->
  forall c s m m' (f : option (gzst gptr GDS GISR)) file sp tp lo E n,
  genvW c s m (owned gr_dblocks gr_iblocks f) sp tp lo -> src_okf f ->
  gzf psegs gaddr zr gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
  gclientW c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genvW c s m' (owned gr_dblocks gr_iblocks f) sp tp lo
  /\ gzf psegs gaddr zr gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m' file f
  /\ gframeW c s s m m' sp [(E, E + n)].
Proof.
  intros zr Hzr c s m m' f file sp tp lo E n Henv SRC GZF CL MU WM MI'.
  destruct (grW_client_write c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply (GzKeep.gzf_keeps gaddr zr gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks Hzr
              grW_zri_keeps); [exact GZF | exact (SRC g eq_refl) |].
    apply (munch_keeps psegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (grW_client_sep c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

(** gzerror at the instance, at a stream relation [zr] that writes outside the footprint and frames keep. *)
Lemma grE_gzerror_at : forall (zr : bool -> mem -> Z -> GDS -> Prop),
  zrd_keep_law psegs gaddr zr gr_dblocks ->
  (forall b W m m' S d, zr b m S d -> munch W m m' -> wmono psegs m m' ->
     disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
     Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) ->
     zr b m' S d) ->
  PLeafGE.gzerror_stmtH gops stack_of gaddr zr gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
    genvW gframeW gclientW src_okf.
Proof.
  intros zr Hzr Hzrf.
  eapply PLeafGE.gzerror_okH.
  all: first [ solve [intros; reflexivity] | exact grW_frame_refl | exact grW_mem_inv | exact grM_own_write
             | exact Hzrf | exact grW_zri_frame | exact grW_client_sep
             | exact (grE_client_write zr Hzr) ].
Qed.

(** gzerror on a handle at [wfin] with nothing of the caller's pending: the handle back at [wfin] as it was, the
    errnum cell and the message as GzReadContractsG's [gzerror_stmtG] says. *)
Lemma gwE_gzerror : forall (f : option (gzst gptr GDS GISR)) (file E : Z),
  src_okf f ->
  gz_contract psegs gzio_pc stack_of gr_dblocks gr_iblocks genvW gframeW FGzerror f (gret gops (gzerror f))
    (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       wfin psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 E
       /\ (E <> 0 -> gclientW c s sp E 4 /\ exists v, rw_cells psegs m E [C4 v]))
    (fun r s' m' a0' =>
       wfin psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells psegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells psegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = Z_to_bv 64 0
          | Some bs => exists P, a0' = Z_to_bv 64 P /\ bytes_at psegs m' P (gz_bytes (bs ++ [0]))
          end).
Proof.
  intros f file E SRC.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hwf & Ha0 & Ha1 & HE) Hlo Hsp Hfc.
  destruct Hwf as [Hf| [Hfe Hz]].
  - pose proof (grE_gzerror_at gr_zrd grW_zrd_keeps grW_zrd_frame f file E SRC) as H.
    unfold gz_contract, call_contract in H.
    eapply implM_mono.
    + exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m c s lo Henv (conj (conj Hf Ha0) (conj Ha1 HE)) Hlo Hsp Hfc).
    + intros r s' ms' Hp. eapply gz_post_monoE; [| exact Hp].
      intros r0 s'0 m'0 a0'0 (Hh & He & Hm). split; [left; exact Hh|]. split; [exact He| exact Hm].
  - pose proof (grE_gzerror_at gr_zrdE grE_zrdE_keep grE_zrdE_frame f file E SRC) as H.
    unfold gz_contract, call_contract in H.
    (*       [gzf_e] is at the stale-aware relation; with nothing pending the handle is not short, so it is [gzf]
       at "some flag" and back (GzContractsE.gzf_e_to_ex / gzf_e_of_ex) *)
    assert (Hsh : forall g, f = Some g -> GzWrite.in_short g = false)
      by (intros g Eg; exact (GzStale.in_short_ain0 g (proj1 (Hz g Eg)))).
    assert (Hfx : gzf psegs gaddr gr_zrdE gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f).
    { unfold gr_zrdE. eapply gzf_e_to_ex; [exact Hfe| exact Hsh]. }
    eapply implM_mono.
    + exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m c s lo Henv (conj (conj Hfx Ha0) (conj Ha1 HE)) Hlo Hsp Hfc).
    + intros r s' ms' Hp. eapply gz_post_monoE; [| exact Hp].
      intros r0 s'0 m'0 a0'0 (Hh & He & Hm). split; [right; split; [| exact Hz]|].
      * eapply gzf_e_of_ex. exact Hh.
      * split; [exact He| exact Hm].
Qed.

End ErrMgE.
