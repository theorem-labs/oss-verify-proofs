(** * GzInst.GzErrMgE2 — minigzip's two gzerror sites with the message's address NAMED (       , minigzip S1,
      2026-11-03;         17:12Z item 3)

    GzInst/GzErrMgE's [gwE_gzerror] (the write handle at [wfin], MgGzc's site after a short gzwrite) and GzInst/
    GzOblMg's [grM_gzerror] (the read handle at [api_okG], MgGzu's site after gzread < 0), each with the [Some bs]
    post at GzR/PLeafGE2's exact form: [a0' = wz (errmsg_at gaddr f) /\ bytes_at m' (errmsg_at gaddr f) (bs ++ [0])],
    where [errmsg_at] is 0x10766 at Z_MEM_ERROR, else the message block's address, else 0x103c6. The proofs are the
    old ones over PLeafGE2. A NEW file, so that nothing built on GzErrMgE / GzOblMg is rebuilt. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg GzOblMgK GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section ErrMgE2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation stack_of := (gzio_stack_of gr_csMg gr_xs).

(** GzErrMgE's [grE_gzerror_at] at PLeafGE2. *)
Lemma grE_gzerror_at2 : forall (zr : bool -> mem -> Z -> GDS -> Prop),
  zrd_keep_law psegs gaddr zr gr_dblocks ->
  (forall b W m m' S d, zr b m S d -> munch W m m' -> wmono psegs m m' ->
     disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
     Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) ->
     zr b m' S d) ->
  gzerror_stmtH2 gops stack_of gaddr zr gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
    genvW gframeW gclientW src_okf.
Proof.
  intros zr Hzr Hzrf.
  eapply gzerror_okH2.
  all: first [ solve [intros; reflexivity] | exact grW_frame_refl | exact grW_mem_inv | exact grM_own_write
             | exact Hzrf | exact grW_zri_frame | exact grW_client_sep
             | exact (grE_client_write zr Hzr) ].
Qed.

(** GzErrMgE's [gwE_gzerror] (the write handle at [wfin]; MgGzc's site), the message's address named. *)
Lemma gwE_gzerror2 : forall (f : option (gzst gptr GDS GISR)) (file E : Z),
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
          | Some bs => a0' = Z_to_bv 64 (errmsg_at gaddr f)
                       /\ bytes_at psegs m' (errmsg_at gaddr f) (gz_bytes (bs ++ [0]))
          end).
Proof.
  intros f file E SRC.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hwf & Ha0 & Ha1 & HE) Hlo Hsp Hfc.
  destruct Hwf as [Hf| [Hfe Hz]].
  - pose proof (grE_gzerror_at2 gr_zrd grW_zrd_keeps grW_zrd_frame f file E SRC) as H.
    unfold gz_contract, call_contract in H.
    eapply implM_mono.
    + exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m c s lo Henv (conj (conj Hf Ha0) (conj Ha1 HE)) Hlo Hsp Hfc).
    + intros r s' ms' Hp. eapply gz_post_monoE; [| exact Hp].
      intros r0 s'0 m'0 a0'0 (Hh & He & Hm). split; [left; exact Hh|]. split; [exact He| exact Hm].
  - pose proof (grE_gzerror_at2 gr_zrdE grE_zrdE_keep grE_zrdE_frame f file E SRC) as H.
    unfold gz_contract, call_contract in H.
    (*       [gzf_e] is at the stale-aware relation; with nothing pending the handle is not short, so it is [gzf]
       at "some flag" and back (GzContractsE.gzf_e_to_ex / gzf_e_of_ex): GzErrMgE's [gwE_gzerror], the same step *)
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

(** GzOblMg's [grM_gzerror] (the read handle at [api_okG]; MgGzu's site), the message's address named. *)
Lemma grM_gzerror2 : gzerror_stmtH2 gops stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                       gr_dblocks gr_iblocks genvW gframeW gclientW api_okG.
Proof.
  eapply gzerror_okH2.
  all: first [ solve [intros; reflexivity] | exact grM_client_write | exact grM_own_write | exact grW_client_sep
             | exact grW_frame_refl | exact grW_mem_inv | exact grW_zrd_frame | exact grW_zri_frame ].
Qed.

End ErrMgE2.
