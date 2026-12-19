(** * GzInst.GzBridgesWE — write(2)'s error-tolerant contract at the W env (       , minigzip S1, 2026-11-03)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(*         (TL 06:37Z item 3, 2026-11-04): ported to minigzip's UBSan image MU by                    usegs,
   gzio_callee_pc_u,        's MgU twins of the image-bound modules, GzU's UCallees / UGzLibP cspecs.  NEW. *)

    [br_write_eW] proves        's [Gz.GzCalleesE.write_spec_e] (    ) at GzEnvW for GzStW's [g_sys_writeW], with
    [wr_ok := fun _ _ => True]: every fd the model writes is one lps answers ([write_resW]); every other call is
    [munr] (a fd below 3, no bytes, or a fd that names no held file).  lps's answers on such a fd fit the E post:
    all the bytes on a write fd, and on an append fd [-EINVAL], [-EFBIG] (errno set, nothing written) or the bytes
    that fit below the size cap ([append_cut], at least one).  So [law_wr_frame gframeW (fun _ _ => True)] is
    trivial, and the W frame needs no write-fd keep (        07:08Z; TL 07:1xZ).  The machine side is
             's [GzBridgesWW.br_write_okW]'s (MuslSys.write_spec); the errno cell is GzBridgesRW's [errno_atW]. NEW.

         (       , 2026-11-03, DEV in        's twin k1w; g-residue 13:50Z item 4): [write_spec_e] now takes
    [wr_refused].  Here it is [wr_refusedW s fd n]: [fd] is an append fd on a held file and lps refuses an [n]-byte
    write on it (EINVAL from the offset, or EFBIG at the size cap); [write_resW] refuses exactly then, with the state
    as it was ([write_resW_ansE]'s refusal arm), so the error post's new conjunct holds.  [genvW_post_gen2] is
    GzBridgesOW's [genvW_post_gen] with the post read at the cleaned ghost and at the real state as two predicates
    (the refusal is a fact of the real fd table, which the cleaned ghost empties). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require ReadWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees GzCalleesE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UGzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesF GzBridgesOW GzWrOkW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzEnvWT GzBrLib GzBridgesRW GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** GzBridgesWW's [write_rd_keepW] at MU's [rd_keepW] (the same text; MU's GzEnvW defines its own [rd_keepW]). *)
Lemma write_rd_keepW_u : forall s fd bs, GzWrOkW.wr_okW s fd -> rd_keepW s (write_ghost fd bs s).
Proof.
  (*        m21 (mirror of          e1's GzBridgesWE): [rd_file] holds of every fd (an inode always has bytes) *)
  intros s fd bs _ fd0 H q off0 E. reflexivity.
Qed.

(** An append below the cap writes at least one byte and at most all of them. *)
Lemma append_cut_len : forall data bs, (Z.of_nat (length data) < RelSpecF.append_max_bytes)%Z -> bs <> [] ->
  (1 <= length (append_cut data bs) <= length bs)%nat.
Proof.
  intros data bs Hd Hb. destruct bs as [|b bs']; [contradiction|]. unfold append_cut.
  (* c0dd863a: no append size cap; [append_cut data bs] is [bs] (Lib/Nodes) *)
  cbn [length]. lia.
Qed.

(** A write to an append fd keeps every fd that reads a held file reading it. *)
Lemma write_rd_keepA : forall s fd bs p off, gfd s fd = Some (FdFileA p off) -> rd_keepW s (write_ghost fd bs s).
Proof.
  (*        m21 (mirror of          e1): [rd_file] holds of every fd (an inode always has bytes, MReadG p6g3) *)
  intros s fd bs p off G fd0 H q off0 E. reflexivity.
Qed.

(**     's [wr_refused] at W: [fd] is an append fd, and lps refuses an [n]-byte write on it (the offset gives
    EINVAL).         m21 (mirror of          e1, team-lead decision 3 option (c)): the file is an inode, whose bytes
    are total, so the middle conjunct names its bytes ([fs_ino_data], was [fs_lookup] of a path = Some data); the
    write-only fd's position refusal is [None] in GzStW's [write_resW] (munr), never reached by the Mg callers. *)
Definition wr_refusedW (s : GSt) (fd n : Z) : Prop :=
  exists p off data, gfd s fd = Some (FdFileA p off) /\ fs_ino_data (gs_fs s) p = data
    /\ rw_pos_einvalb off n = true.
(* c0dd863a: no -EFBIG size cap; lps refuses an append only by the position test (GzStW [wref_ghostW]) *)

(**         (NWriteR): GzStW's [wref_ghostW] answers exactly at [wr_refusedW], with EINVAL or EFBIG. *)
Lemma wref_ghostW_refused : forall s fd n e, wref_ghostW s fd n = Some e ->
  (e = EINVAL \/ e = EFBIG) /\ wr_refusedW s fd n.
Proof.
  intros s fd n e H. unfold wref_ghostW in H.
  destruct (gfd s fd) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]|] eqn:G;
    try discriminate H.
  destruct (rw_pos_einvalb off n) eqn:EI.
  - injection H as <-. split; [left; reflexivity|]. exists p, off, (fs_ino_data (gs_fs s) p).
    split; [exact G|]. split; [reflexivity| exact EI].
  - discriminate H.
Qed.

Lemma wr_refusedW_ghost : forall s fd n, wr_refusedW s fd n -> exists e, wref_ghostW s fd n = Some e.
Proof.
  intros s fd n (p & off & data & G & Fp & R). unfold wref_ghostW. rewrite G, R.
  eexists; reflexivity.
Qed.

(** lps's answers on a fd the model writes: a count in [1, n] with the read fds kept and the program part kept, or
    -EINVAL / -EFBIG with the state as it was and the write refused. *)
Lemma write_resW_ansE : forall s fd bs r s', write_resW s fd bs = Some (r, s') -> bs <> [] ->
  (Z.of_nat (length bs) < 2 ^ 63)%Z ->
  ((1 <= r <= Z.of_nat (length bs))%Z /\ rd_keepW s s' /\ gs_p s' = gs_p s)
  \/ ((r = - EINVAL \/ r = - EFBIG)%Z /\ s' = s /\ wr_refusedW s fd (Z.of_nat (length bs))).
Proof.
  intros s fd bs r s' W Hb Hl. unfold write_resW in W.
  destruct (gfd s fd) as [e|] eqn:G; [| discriminate W].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate W.
  - (* FdFileW;        m21 (mirror of          e1, decision 3 (c)): the position refusal is [None] in [write_resW] *)
    destruct (rw_pos_einvalb off (Z.of_nat (length bs))) eqn:EI; [discriminate W|].
    injection W as <- <-. left.
    assert (LW : bv_unsigned (len_word bs) = Z.of_nat (length bs)).
    { unfold len_word. rewrite unsigned_lit; [reflexivity|]. lia. }
    rewrite LW. split; [destruct bs; [contradiction| cbn [length]; lia]|].
    split; [intros fd0 H q off0 E; reflexivity|].
    apply GzBridgesF.write_ghost_p.
  - (* FdFileA *)
    destruct (rw_pos_einvalb off (Z.of_nat (length bs))) eqn:EI.
    { injection W as <- <-. right. split; [left; reflexivity|]. split; [reflexivity|].
      exists p, off, (fs_ino_data (gs_fs s) p). split; [exact G|]. split; [reflexivity| exact EI]. }
    (* c0dd863a: no -EFBIG size cap (GzStW [write_resW]) *)
    injection W as <- <-. left.
    set (data := fs_ino_data (gs_fs s) p).
    assert (CL : (1 <= length (append_cut data bs) <= length bs)%nat)
      by (unfold append_cut; destruct bs; [contradiction| cbn [length]; lia]).
    assert (LW : bv_unsigned (len_word (append_cut data bs)) = Z.of_nat (length (append_cut data bs))).
    { unfold len_word. rewrite unsigned_lit; [reflexivity|]. lia. }
    rewrite LW. split; [lia|].
    split; [exact (write_rd_keepA s fd (append_cut data bs) p off G)|]. apply GzBridgesF.write_ghost_p.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzBridgesOW's [genvW_post_gen] at MU (the same text over MU's GzEnv / GzEnvW). *)
Lemma genvW_post_gen_u : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> rd_keepW s st ->
  (forall m' a0, R a (gclean st) m' a0 -> R a st m' a0) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R a
    (gclean st) ms' ->
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R a st ms'.
Proof.
  intros A a st K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L Kk HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [exact Fr| exact Kk]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

(** GzBrLib's [sys1_gz_post], with the post read at the call's errno cell. *)
Lemma sys1_gz_post_e : forall {A} (r : A) (O : list (gptr * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo fr v
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - fr -> 0 <= fr -> frm0 fc -> O' r = O ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  sys1_post fr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  (forall m', rw_cells usegs m' (errno_addr tp) [C4 (cerrno v errv)] -> R r s' m' (cret v)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) O' R r s' ms1.
Proof.
  intros A r O O' R c s s' m lo fr v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfr Hfc HO Hp Hg POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR').
  destruct (genv_sys c s s' m m' O sp tp lo fr Henv Hlo Hfr MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg)
    as [Henv' Hfr'].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr'|]. split; [exact (keeps_sys c s m m' O sp tp lo fr Henv Hlo MU WM)| apply HR; exact ERR'].
Qed.

(** GzBridgesOW's [genvW_post_gen] with the post at the cleaned ghost ([R1]) and at the real state ([R2]) apart. *)
Lemma genvW_post_gen2 : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R1 R2 : A -> GSt -> mem -> word -> Prop) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> rd_keepW s st ->
  (forall m' a0, R1 a (gclean st) m' a0 -> R2 a st m' a0) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R1 a
    (gclean st) ms' ->
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R2 a st ms'.
Proof.
  intros A a st K O' R1 R2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L Kk HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [exact Fr| exact Kk]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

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

(**     's [Hpick] (GzP/GzCompE) at W: the model's fresh bytes are any byte list of the length (GzSt's [g_fresh] is
    [mpick]; GzModelsRSW's [grW_fresh] without its pointer premise). *)
Lemma gW_pick : forall (p : gptr) (n : Z) (s : GSt) (Q : list Z -> GSt -> machine_state -> Prop) (ms : machine_state)
    (bs : list Z), zlen bs = n -> Forall (fun c => 0 <= c < 256) bs -> Q bs s ms -> implM usegs (gfresh opsW p n) s Q ms.
Proof.
  intros p n s Q ms bs Hn Hb HQ. cbn [gfresh gzopsW]. unfold g_fresh.
  apply (implM_pick usegs n (fun bs0 => mret (map byte_of bs0)) s Q ms bs).
  rewrite fit_id by (unfold zlen in Hn; lia). rewrite map_byte_of_id by exact Hb.
  apply implM_ret. apply evt_done. exact HQ.
Qed.

Variable cstk : gz_callee -> Z.
Hypothesis CSTK_WRITE : 16 <= cstk CWrite.

(**         (NWriteR, TL 15:20Z option (i)): GzStW's refused arm at musl's write, through MuslSys's [write_specR]:
    no byte of the buffer is read, so only the count and the buffer's range inside user space are premises. *)
Lemma write_refused_implW : forall (fd B : Z) (bs : list Z) (e : Z) (s : GSt) (m : mem)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc errv lo
    (Q : Z -> GSt -> machine_state -> Prop),
  stk usegs m lo (bv_unsigned sp) -> rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m ->
  3 <= fd < 2 ^ 32 -> 1 <= zlen bs -> zlen bs <= GZ_MAXPUT -> 0 <= B -> B + zlen bs <= UTOP ->
  lo <= bv_unsigned sp - 16 -> errno_addr tp + 4 <= bv_unsigned sp - 16 -> 164 <= bv_unsigned tp ->
  wref_ghostW s fd (zlen bs) = Some e ->
  (forall ms1, sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (- e) ms1 ->
     Q (- e) s ms1) ->
  implM usegs (msys (NWriteR fd (zlen bs)) (dec_isW (- e) (- e))) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_write)) fc None m (seg_rom usegs)).
Proof.
  intros fd B bs e s m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc errv lo
    Q ST ERR MI FD N1 NM B0 BT LO SEP TP WG HQ.
  unfold UTOP in BT.
  assert (MSPEC := write_specR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd (zlen bs) errv lo ST ERR MI eq_refl eq_refl FD N1
                     ltac:(unfold MAX_RW_COUNT, GZ_MAXPUT in *; lia)
                     ltac:(rewrite unsigned_lit by lia; lia) LO (or_introl SEP) TP).
  pose proof (wref_ghostW_range s fd (zlen bs) e WG) as Er.
  apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp v Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> ->].
  assert (Hd' : dec_ret (eff0 (wz (- e))) = Some (- e))
    by (rewrite dec_ret_eff0; f_equal; apply GzBridgesOW.ret_z_wz; right; exists e; split; [exact Er| reflexivity]).
  eapply evt_mono; [exact (Hk _ (- e) Hd')|]. intros ms' Hp. exact (HQ ms' Hp).
Qed.

Lemma br_write_eW : write_spec_e usegs opsW gzio_callee_pc_u cstk gaddr genvW gframeW (fun _ _ => True) wr_refusedW
                      errno_atW.
Proof.
  intros O fd B bs Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [Henv L] (_ & SRC & Ha0 & Ha1 & Ha2 & PLACE) Hlo Hsp Hfc. subst a0 a1 a2. rewrite (gzw_wz fd).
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
  change (gzio_callee_pc_u CWrite) with (symaddr Symbols.Ubsan.s_write).
  unfold c_write. cbn [gsys_write gbind gret gzopsW].
  apply implM_bind with
    (Q1 := fun v st ms1 =>
             (((1 <= v <= zlen bs) /\ rd_keepW s st /\ gs_p st = gs_p s)
              \/ ((v = - EINVAL \/ v = - EFBIG) /\ st = s /\ wr_refusedW s fd (zlen bs)))
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1).
  2:{ intros r s' ms1 (RA & POST). apply implM_ret. apply evt_done.
      assert (KP : rd_keepW s s' /\ gs_p s' = gs_p s)
        by (destruct RA as [(_ & K & P) | (_ & -> & _)]; [split; assumption| split; [apply rd_keepW_refl| reflexivity]]).
      eapply genvW_post_gen2 with
        (R1 := fun (r0 : Z + Z) (s0' : GSt) (m0 : mem) (a0' : word) =>
                 match r0 with
                 | inl k => (0 < zlen bs -> 0 < k) /\ 0 <= k <= zlen bs /\ a0' = wz k
                 | inr e => 0 < e < 4096 /\ a0' = gzw (-1) /\ errno_atW s0' m0 e
                 end); [exact L| exact (proj1 KP)| |].
      { intros m0 a0' H. destruct RA as [(Hr1 & _) | (Hv & -> & WRF)].
        - unfold sys_failed in H |- *.
          replace ((-4095 <=? r) && (r <? 0)) with false in H |- *
            by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
          exact H.
        - destruct (sys_failed r); [| exact H].
          destruct H as (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact WRF|].
          (* 1.4 (A): a refused write is -EINVAL or -EFBIG, never -EAGAIN *)
          destruct Hv as [-> | ->]; intro Hx; vm_compute in Hx; discriminate Hx. }
      apply (sys1_gz_post_e (if sys_failed r then inr (- r) else inl r) O (fun _ => O) _ c (gclean s) (gclean s') m lo
               16 r ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc
               eq_refl (proj2 KP) (ghost_keep_gclean s s') POST).
      intros m' EA. unfold sys_failed, cret, cerrno in *.
      destruct RA as [(Hr1 & _) | ([-> | ->] & _)].
      - replace ((-4095 <=? r) && (r <? 0)) with false
          by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
        replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn iota beta. split; [intros _; lia|]. split; [lia| reflexivity].
      - replace ((-4095 <=? - EINVAL) && (- EINVAL <? 0)) with true by reflexivity.
        replace (- EINVAL <? 0) with true in EA by reflexivity.
        cbn iota beta. rewrite Z.opp_involutive in EA |- *.
        split; [unfold EINVAL; lia|]. split; [first [reflexivity | rewrite gzw_wz; reflexivity]|].
        unfold errno_atW. rewrite <- TPv. exact EA.
      - replace ((-4095 <=? - EFBIG) && (- EFBIG <? 0)) with true by reflexivity.
        replace (- EFBIG <? 0) with true in EA by reflexivity.
        cbn iota beta. rewrite Z.opp_involutive in EA |- *.
        split; [unfold EFBIG; lia|]. split; [first [reflexivity | rewrite gzw_wz; reflexivity]|].
        unfold errno_atW. rewrite <- TPv. exact EA. }
  unfold g_sys_writeW. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (1 <=? zlen bs)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [Gfd Gn]. apply Z.leb_le in Gn.
  assert (NE : bytes_of bs <> []) by (intros E0; rewrite E0 in LEN; cbn in LEN; unfold zlen in Gn; rewrite <- LEN in Gn;
                                      cbn in Gn; lia).
  destruct (wref_ghostW s fd (zlen bs)) as [e|] eqn:WG.
  { (*         (NWriteR): the refused arm, through the node that reads no byte *)
    assert (FDr : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                         apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
    pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOPr. rewrite LEN in TOPr. fold (zlen bs) in TOPr.
    destruct (wref_ghostW_refused s fd (zlen bs) e WG) as (Ee & WRF).
    apply (write_refused_implW fd B bs e s m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 F fc errv lo _ ST ERR MI FDr Gn Hn ltac:(lia) TOPr Hlo16 SEP TP164 WG).
    intros ms1 Hp. split; [| exact Hp]. right. split; [destruct Ee as [-> | ->]; [left| right]; reflexivity|].
    split; [reflexivity| exact WRF]. }
  destruct (write_resW s fd (bytes_of bs)) as [[r s']|] eqn:WR; [| apply implM_unr].
  pose proof (write_resW_ansE s fd (bytes_of bs) r s' WR NE
                ltac:(rewrite LEN; unfold GZ_MAXPUT, zlen in *; lia)) as RA.
  rewrite LEN in RA. fold (zlen bs) in RA.
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. unfold UTOP in TOP.
  assert (MSPEC := write_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd (bytes_of bs) errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact SRC) ERR MI eq_refl
                     ltac:(unfold zlen; rewrite LEN; reflexivity) FD
                     ltac:(unfold zlen in Gn; lia) ltac:(rewrite LEN; unfold MAX_RW_COUNT, GZ_MAXPUT, zlen in *; lia)
                     ltac:(rewrite unsigned_lit by lia; exact TOP) Hlo16 (or_introl SEP)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; unfold zlen in SEP2; exact SEP2) TP164).
  assert (Hr : 0 <= r < 2 ^ 63 \/ (exists e, 1 <= e <= 4095 /\ r = - e)).
  { destruct RA as [RA1 | RA2].
    - left. destruct RA1 as [Hr1 _]. unfold zlen, GZ_MAXPUT in *. lia.
    - right. destruct RA2 as [Hre _]. destruct Hre as [Hre | Hre].
      + exists EINVAL. unfold EINVAL in *. lia.
      + exists EFBIG. unfold EFBIG in *. lia. }
  apply implM_bind with
    (Q1 := fun v st ms1 => v = r /\ st = s /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m r ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> ->].
    assert (Hd' : dec_ret (eff0 (wz r)) = Some r) by (rewrite dec_ret_eff0; f_equal; apply GzBridgesOW.ret_z_wz; exact Hr).
    eapply evt_mono; [exact (Hk _ r Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
  - intros v st ms1 (-> & -> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = s' /\ ms2 = ms1).
    + change (mput s') with (mupd (fun _ : GSt => s')). apply implM_upd. apply evt_done. split; reflexivity.
    + intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done. split; [exact RA| exact POST].
Qed.

(**         (NWriteR, TL 15:20Z option (i)):     's [write_spec_r] at GzEnvW for GzStW's [g_sys_writeW]: a write
    lps refuses, from any buffer whose range is inside user space; -1 with errno, the state and so the refusal kept.
    The model answers it through [NWriteR] ([write_refused_implW]), so no byte of the buffer is read. *)
Lemma br_write_rW : write_spec_r usegs opsW gzio_callee_pc_u cstk gaddr genvW gframeW (fun _ _ => True) wr_refusedW
                      errno_atW.
Proof.
  intros O fd B bs Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [Henv L] (_ & WRF & B0 & BT & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc. subst a0 a1 a2. rewrite (gzw_wz fd).
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  destruct (genv_parts c (gclean s) m O sp tp lo Henv) as (MI & LOSP & ST & errv & ERR).
  destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gzio_callee_pc_u CWrite) with (symaddr Symbols.Ubsan.s_write).
  unfold c_write. cbn [gsys_write gbind gret gzopsW].
  apply implM_bind with
    (Q1 := fun v st ms1 =>
             (exists e, v = - e /\ (e = EINVAL \/ e = EFBIG)) /\ st = s
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1).
  2:{ intros r s' ms1 ((e & -> & Ee) & -> & POST). apply implM_ret. apply evt_done.
      eapply genvW_post_gen2 with
        (R1 := fun (r0 : Z + Z) (s0' : GSt) (m0 : mem) (a0' : word) =>
                 exists e0, r0 = inr e0 /\ 0 < e0 < 4096 /\ a0' = gzw (-1) /\ errno_atW s0' m0 e0);
        [exact L| apply rd_keepW_refl | |].
      { intros m0 a0' (e0 & He0 & H1 & H2 & H3). exists e0.
        split; [exact He0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact WRF]. }
      apply (sys1_gz_post_e (if sys_failed (- e) then inr (- - e) else inl (- e)) O (fun _ => O) _ c (gclean s)
               (gclean s) m lo 16 (- e) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16
               ltac:(lia) Hfc eq_refl eq_refl (ghost_keep_gclean s s) POST).
      intros m' EA. unfold sys_failed, cret, cerrno in *.
      destruct Ee as [-> | ->].
      - replace ((-4095 <=? - EINVAL) && (- EINVAL <? 0)) with true by reflexivity.
        replace (- EINVAL <? 0) with true in EA by reflexivity.
        cbn iota beta. rewrite Z.opp_involutive in EA |- *. exists EINVAL.
        split; [reflexivity|]. split; [unfold EINVAL; lia|]. split; [first [reflexivity | rewrite gzw_wz; reflexivity]|].
        unfold errno_atW. rewrite <- TPv. exact EA.
      - replace ((-4095 <=? - EFBIG) && (- EFBIG <? 0)) with true by reflexivity.
        replace (- EFBIG <? 0) with true in EA by reflexivity.
        cbn iota beta. rewrite Z.opp_involutive in EA |- *. exists EFBIG.
        split; [reflexivity|]. split; [unfold EFBIG; lia|].
        split; [first [reflexivity | rewrite gzw_wz; reflexivity]|].
        unfold errno_atW. rewrite <- TPv. exact EA. }
  unfold g_sys_writeW. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (1 <=? zlen bs)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [Gfd Gn]. apply Z.leb_le in Gn.
  assert (FDr : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                       apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  destruct (wr_refusedW_ghost s fd (zlen bs) WRF) as [e WG]. rewrite WG.
  destruct (wref_ghostW_refused s fd (zlen bs) e WG) as (Ee & _).
  apply (write_refused_implW fd B bs e s m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
           s11 t3 t4 t5 t6 F fc errv lo _ ST ERR MI FDr Gn (proj2 Hn) B0 BT Hlo16 SEP TP164 WG).
  intros ms1 Hp. split; [exists e; split; [reflexivity| exact Ee]|]. split; [reflexivity| exact Hp].
Qed.

End WithCeiling.
