(** * GzInst.GzBridgesWW — write's callee contract at the W env (HNE-3     ;          , 2026-11-02)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)

    [br_write_okW] proves [Gz.GzCallees.write_ok_spec] at GzEnvW ([genvW] / [gframeW]) for GzStW's [g_sys_writeW],
    with        's [GzWrOkW.wr_okW] (        18:39Z, d056efd5): the fd writes a held file, so lps's write writes every
    byte ([wr_okW_write]).  The machine side is [GzBridgesF.br_write_ok]'s (musl's write); the answer is accepted by
    [dec_isW] ([dec_ret] of the machine's return, [GzBridgesOW.ret_z_wz]); the ghost's write keeps every fd that reads
    a held file ([write_rd_keepW]); GzEnv's post at the cleaned ghosts read at W ([genvW_post_gen]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzEnvWT GzGhost GzBrLib GzBridgesF
  GzBridgesOW GzWrOkW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A write on a fd that writes a held file keeps every fd that reads a held file reading it. *)
Lemma write_rd_keepW : forall s fd bs, wr_okW s fd -> rd_keepW s (write_ghost fd bs s).
Proof.
  (*          b1 (#2049): [rd_file] holds of every fd (an inode always has bytes, MReadG p6g3) *)
  intros s fd bs W fd0 H q off0 E. reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation opsW := (gzopsW strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).

Variable cstk : gz_callee -> Z.
Hypothesis CSTK_WRITE : 16 <= cstk CWrite.

(** [GzBridgesF.br_write_ok] at GzEnvW with [wr_ok := wr_okW]: all [zlen bs] bytes, lps's answer on a fd that
    writes a held file; a call the model does not take (fd below 3, 0 bytes) is munr. *)
Lemma br_write_okW : write_ok_spec psegs opsW gzio_callee_pc cstk gaddr genvW gframeW wr_okW.
Proof.
  intros O fd B bs Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [Henv L] (WOK & SRC & Ha0 & Ha1 & Ha2 & PLACE) Hlo Hsp Hfc. subst a0 a1 a2. rewrite gzw_wz.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  destruct (genv_parts c (gclean s) m O sp tp lo Henv) as (MI & LOSP & ST & errv & ERR).
  destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gz_bytes bs) with (bytes_of bs) in SRC.
  pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
  assert (LEN : length (bytes_of bs) = length bs) by (unfold bytes_of; apply length_map).
  assert (SEP2 : B + zlen bs <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B).
  { destruct PLACE as [(p & k & Hpk & Hp1 & Hp2) | Hab]; [left| right; exact Hab].
    destruct (genv_block c (gclean s) m O sp tp lo (oblock (p, k)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpk)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp1, Hp2. lia. }
  change (gzio_callee_pc CWrite) with (symaddr Symbols.Plain.s_write).
  unfold c_write. cbn [gsys_write gbind gret gzopsW].
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ 1 <= zlen bs /\ gs_p st = gs_p s /\ rd_keepW s st
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  2:{ intros v st ms1 (-> & N1 & Hp & Hk & POST). apply implM_ret. apply evt_done.
      replace (sys_failed (zlen bs)) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      eapply genvW_post_gen; [exact L| exact Hk| intros ? ? H; exact H|].
      apply (sys1_gz_post (inl (zlen bs)) O [] (fp_of gaddr O) (fun _ => O) _ c (gclean s) (gclean st) m lo 16
               (zlen bs) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc
               eq_refl eq_refl (or_intror eq_refl) Hp (ghost_keep_gclean s st) POST).
      intros m'. split; [reflexivity|]. unfold cret. replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity. }
  unfold g_sys_writeW. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (1 <=? zlen bs)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [Gfd Gn]. apply Z.leb_le in Gn.
  rewrite (wr_okW_noref s fd (zlen bs) WOK). cbv beta iota.  (*         (NWriteR): no refused arm on a write fd *)
  (*          b1 (#2049): wr_okW_write takes the write's length below 2^62 (lps's position test) *)
  rewrite (wr_okW_write s fd (bytes_of bs) WOK ltac:(rewrite LEN; unfold GZ_MAXPUT in Hn; unfold zlen in *; lia)).
  cbv beta iota.
  assert (LW : bv_unsigned (len_word (bytes_of bs)) = zlen bs).
  { unfold len_word. rewrite LEN. unfold zlen in *. rewrite unsigned_lit; [reflexivity|].
    unfold GZ_MAXPUT in Hn. lia. }
  rewrite LW.
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  assert (NE : bytes_of bs <> []) by (intros E0; rewrite E0 in LEN; cbn in LEN; unfold zlen in Gn; rewrite <- LEN in Gn;
                                      cbn in Gn; lia).
  pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. unfold UTOP in TOP.
  assert (MSPEC := write_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd (bytes_of bs) errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact SRC) ERR MI eq_refl
                     ltac:(unfold zlen; rewrite LEN; reflexivity) FD
                     ltac:(unfold zlen in Gn; lia) ltac:(rewrite LEN; unfold MAX_RW_COUNT, GZ_MAXPUT, zlen in *; lia)
                     ltac:(rewrite unsigned_lit by lia; exact TOP) Hlo16 (or_introl SEP)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; unfold zlen in SEP2; exact SEP2) TP164).
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ st = s
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> ->].
    assert (Hd' : dec_ret (eff0 (wz (zlen bs))) = Some (zlen bs)).
    { rewrite dec_ret_eff0. f_equal. apply ret_z_wz. left. unfold zlen, GZ_MAXPUT in *. lia. }
    eapply evt_mono; [exact (Hk _ (zlen bs) Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
  - intros v st ms1 (-> & -> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = write_ghost fd (bytes_of bs) s /\ ms2 = ms1).
    + change (mput (write_ghost fd (bytes_of bs) s)) with (mupd (fun _ : GSt => write_ghost fd (bytes_of bs) s)).
      apply implM_upd. apply evt_done. split; reflexivity.
    + intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [exact Gn|]. split; [apply write_ghost_p|].
      split; [exact (write_rd_keepW s fd (bytes_of bs) WOK)| exact POST].
Qed.

End WithCeiling.
