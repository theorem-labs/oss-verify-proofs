(** * GzInst.GzBridgesRW — read's callee contract at GzStW (       , HNE-3     (iii); gzio row 1 under R1 at
      alloc_forced_cfg; DRAFT in        's R1 twin)

    R0's [MgU.GzR.GzReadCallsG.read_spec] (              , bce27236) at the GzStW instance: [gzopsW]'s read node
    ([GzStW.g_sys_readW]: lps's answer from the ghost, the response filtered by [dec_rdW]) over [GzEnvW]'s world,
    from musl's read on the machine ([MgU.GzInst.GzReadMW.read_spec_n]).  errno at the instance is the cell at [RERRNO]
    (tp - 164 at the main thread's tp): [errno_atW].
    - [read_resW_ans]: the ghost's answer is an errno with nothing read and the ghost kept, or the bytes read with
      the heap and the file system kept;
    - [read_resW_keep]: a read keeps every fd's [rd_file];
    - [genv_sys_dst] / [genvW_sys_dst]: GzEnv's [genv_sys] for a wrapper that also writes [B, B + n), inside an
      owned block or in the caller's own memory;
    - [br_readW]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBrLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzReadMW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** errno's cell at the instance holds [e]. *)
Definition errno_atW (_ : GSt) (m : mem) (e : Z) : Prop := rw_cells usegs m RERRNO [C4 (wz e)].

(* ------------------------------------------------------------------------- *)
(* The ghost's answer                                                        *)
(* ------------------------------------------------------------------------- *)

Lemma read_resW_ans : forall s fd n r bs s', 0 <= n < 2 ^ 63 -> read_resW s fd n = Some (r, bs, s') ->
  (1 <= - r <= 4095 /\ bs = [] /\ s' = s)
  \/ (r = zlen bs /\ zlen bs <= n /\ gs_fs s' = gs_fs s /\ gs_p s' = gs_p s).
Proof.
  intros s fd n r bs s' Hn H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection H as <- <- <-; left; split; [unfold EBADF; lia| split; reflexivity]].
  (* #2049 (       m1): FdEntry has 13 kinds; the read arm tests the position first and reads the inode *)
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate H;
    try (injection H as <- <- <-; left; split; [unfold EBADF, EISDIR; lia| split; reflexivity]).
  destruct (rw_pos_einvalb off n); injection H as <- <- <-.
  - left. split; [unfold EINVAL; lia| split; reflexivity].
  - right. split; [reflexivity|]. split.
    + unfold zlen. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia.
    + split; reflexivity.
Qed.

(** zlib 1.4 (      , 2026-11-12; the plain GzInst/GzBridgesRW's lemma of       , word for word): a read never
    answers EAGAIN (the callee statement asks it of a failed read). *)
Lemma read_resW_nag : forall s fd n r bs s', 0 <= n < 2 ^ 63 -> read_resW s fd n = Some (r, bs, s') -> r <> - EAGAIN.
Proof.
  intros s fd n r bs s' Hn H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection H as <- <- <-; unfold EBADF, EAGAIN; lia].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate H;
    try (injection H as <- <- <-; unfold EBADF, EISDIR, EAGAIN; lia).
  destruct (rw_pos_einvalb off n); injection H as <- <- <-; [unfold EINVAL, EAGAIN; lia|].
  unfold zlen, EAGAIN. lia.
Qed.

Lemma read_resW_keep : forall s fd n r bs s', read_resW s fd n = Some (r, bs, s') -> rd_keepW s s'.
Proof.
  (* #2049 (       m1): [rd_file] holds of every fd (an inode always has bytes; GzM/MReadG p6g3) *)
  intros s fd n r bs s' H fd' R' i off G. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* A wrapper that writes a buffer                                            *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** Where [dst_ok]'s buffer lies: inside an owned block (no client write), or the caller's own memory. *)
Lemma dst_where : forall (c : gcl) (s : GSt) (sp : word) (O : list (gptr * Z)) X B n,
  dst_ok gaddr O X B n -> (X = [] \/ gclient c s sp B n) ->
  (X = [] /\ exists b, In b (oblocks O) /\ In (blk_addr b, blk_addr b + blk_size b) (fp_of gaddr O)
                       /\ blk_addr b <= B /\ B + n <= blk_addr b + blk_size b)
  \/ (X = [(B, B + n)] /\ gclient c s sp B n).
Proof.
  intros c s sp O X B n Hdst Hcl. destruct Hdst as [[-> Hown] | ->].
  - left. split; [reflexivity|]. apply Forall_cons_iff in Hown as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
    destruct (fp_of_oblocks O _ Hin) as (b & Hb & Eb). injection Eb as -> ->.
    exists b. split; [exact Hb|]. split; [exact Hin| lia].
  - right. split; [reflexivity|]. destruct Hcl as [Hx | Hc]; [discriminate Hx| exact Hc].
Qed.

Lemma genv_sys_dst : forall c s m m' O sp tp lo k B n X,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k -> 0 <= n ->
  dst_ok gaddr O X B n -> (X = [] \/ gclient c s sp B n) ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (B, B + n); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) ->
  genv c s m' O sp tp lo /\ gframe c s s m m' sp X.
Proof.
  intros c s m m' O sp tp lo k B n X E Hk Hk0 Hn0 Hdst Hcl MU WM MI' ST' ERR'.
  pose proof E as (_ & _ & _ & SPB & _ & _ & LOSP & LOC & LOG & _ & TP & _).
  assert (TPv : bv_unsigned tp + -164 = RERRNO) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  pose proof (dst_where c s sp O X B n Hdst Hcl) as WHERE.
  split.
  - eapply genv_munch_e; [exact E| exact MU| exact WM| exact MI'| | | exact ST'| lia| lia| exact ERR'| reflexivity
                         | apply ghost_keep_refl].
    + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor; [| constructor]].
      * unfold rclient_write_ok. cbn [fst snd].
        destruct WHERE as [(_ & b & Hb & _ & H1 & H2) | (_ & Hc)].
        -- right; right. exists b. split; [apply in_or_app; left; exact Hb| lia].
        -- destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
           ++ left. lia.
           ++ right; right. exists b2. split; [apply in_or_app; right; exact Hb2| lia].
           ++ right; left. unfold gstatic, MgU.MallocP.RMallocRep.RGOT_SSP, MgU.MallocP.RMallocRep.RLIBC in *. lia.
      * right; left. cbn [fst snd]. rewrite TPv. unfold RERRNO, MgU.MallocP.RMallocRep.RLIBC, RCTX, RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP.
        lia.
    + intros a Ha. cbn [outside]. rewrite TPv.
      split; [unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *; lia|].
      split; [| split; [unfold RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *; lia| exact I]].
      destruct WHERE as [(_ & b & Hb & _ & H1 & H2) | (_ & Hc)].
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
        unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
        -- unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
        -- destruct (genv_block c s m O sp tp lo b2 E ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
           unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
        -- unfold gstatic, RAUXV_CELL, MgU.MallocP.RMallocRep.RLIBC, RCTX, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
    intros a Ha Hk' Hout. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. rewrite TPv.
    split; [intros [H1 H2]; pose proof (gkept_below c s m O sp tp lo a E Hk' H2); lia|].
    split; [| split; [| exact I]].
    + destruct WHERE as [(-> & b & Hb & Hin & H1 & H2) | (-> & _)].
      * intros [H3 H4]. pose proof (gkept_own c s m O sp tp lo a E Ha Hk') as GO. cbn [outside] in GO.
        destruct GO as [_ GO]. apply (outside_mem _ _ _ a Hin GO). lia.
      * cbn [outside] in Hout. exact (proj1 Hout).
    + intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
      * unfold RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
        unfold RERRNO, GLOBALS_TOP in *. lia.
      * unfold gstatic in Hs. lia.
Qed.

Lemma genvW_sys_dst : forall c s s' m m' O sp tp lo k B n X,
  genvW c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k -> 0 <= n ->
  dst_ok gaddr O X B n -> (X = [] \/ gclientW c s sp B n) ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (B, B + n); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> gs_fs s' = gs_fs s -> rd_keepW s s' ->
  genvW c s' m' O sp tp lo /\ gframeW c s s' m m' sp X.
Proof.
  intros c s s' m m' O sp tp lo k B n X [E L] Hk Hk0 Hn0 Hdst Hcl MU WM MI' ST' ERR' Ep Efs Kk.
  assert (Hcl' : X = [] \/ gclient c (gclean s) sp B n) by (destruct Hcl as [H|[H _]]; [left; exact H| right; exact H]).
  destruct (genv_sys_dst c (gclean s) m m' O sp tp lo k B n X E Hk Hk0 Hn0 Hdst Hcl' MU WM MI' ST' ERR') as [E' F].
  pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _ & TP & _).
  assert (TPv : bv_unsigned tp + -164 = RERRNO) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  assert (Ec : gclean s' = gclean s) by exact (gclean_same s s' Ep Efs).
  split; [split; [rewrite Ec; exact E'|] | split; [rewrite Ec; exact F| exact Kk]].
  unfold loc_cell in *. apply (rw_cells_agree_munch m m' LOCALE_CELL [C8 (wz GLOBAL_LOCALE)] _ L MU WM).
  intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. rewrite TPv.
  split; [unfold LOCALE_CELL, RATP, GLOBALS_TOP in *; lia|].
  split; [| split; [unfold LOCALE_CELL, RATP, RERRNO in *; lia| exact I]].
  destruct Hdst as [[-> Hown] | ->].
  - apply Forall_cons_iff in Hown as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
    destruct (fp_of_oblocks O _ Hin) as (b & Hb & Eb). injection Eb as -> ->.
    destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
    unfold LOCALE_CELL, RATP in *. lia.
  - destruct Hcl as [Hx|[_ Hx]]; [discriminate Hx|]. unfold loc_away, LOCALE_CELL in *. lia.
Qed.

(** The intervals a call keeps miss its frame, its buffer and errno. *)
Lemma keeps_dst : forall c s m m' O sp tp lo k B n Kx,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k ->
  disj_all [(B, B + n)] Kx -> kx_off gaddr O sp Kx ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (B, B + n); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono usegs m m' -> keeps usegs Kx m m'.
Proof.
  intros c s m m' O sp tp lo k B n Kx E Hk Hk0 Hdisj Hkx MU WM.
  pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _ & TP & _).
  assert (TPv : bv_unsigned tp + -164 = RERRNO) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  apply (munch_keeps usegs _ Kx m m' MU WM). intros x Hx.
  destruct (not_outside_in Kx x Hx) as (l & h & Hin & Hlh).
  unfold disj_all in Hdisj. rewrite Forall_forall in Hdisj. specialize (Hdisj (l, h) Hin). cbn [fst snd disjoint_from] in Hdisj.
  unfold kx_off in Hkx. rewrite Forall_forall in Hkx. specialize (Hkx (l, h) Hin). cbn [fst] in Hkx.
  cbn [outside]. rewrite TPv.
  split; [| split; [lia| split; [| exact I]]].
  - destruct Hkx as [Hown | Hab]; [| lia].
    apply Forall_cons_iff in Hown as [(lo' & hi' & Hin' & H1 & H2) _]. cbn [fst snd] in H1, H2.
    destruct (fp_of_oblocks O _ Hin') as (b & Hb & Eb). injection Eb as -> ->.
    destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2). lia.
  - destruct Hkx as [Hown | Hab]; [| unfold RERRNO, GLOBALS_TOP in *; lia].
    apply Forall_cons_iff in Hown as [(lo' & hi' & Hin' & H1 & H2) _]. cbn [fst snd] in H1, H2.
    destruct (fp_of_oblocks O _ Hin') as (b & Hb & Eb). injection Eb as -> ->.
    destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
    unfold RERRNO in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* read                                                                      *)
(* ------------------------------------------------------------------------- *)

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

(** The bytes a read leaves in its buffer. *)
Lemma gz_bytes_unsigned : forall bs : list byte, gz_bytes (map bv_unsigned bs) = bs.
Proof.
  induction bs as [|b bs IH]; cbn; [reflexivity|]. unfold gz_bytes in IH. rewrite IH. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma gz_bytes_lput0 : forall (w : list Z) (bs : list byte), (length bs <= length w)%nat ->
  gz_bytes (lput w 0 (map bv_unsigned bs)) = bs ++ skipn (length bs) (gz_bytes w).
Proof.
  intros w bs Hl. unfold lput. replace (Z.to_nat 0) with 0%nat by reflexivity. rewrite firstn_O, app_nil_l.
  rewrite length_map. cbn [Nat.add]. unfold gz_bytes. rewrite map_app, skipn_map. f_equal.
  exact (gz_bytes_unsigned bs).
Qed.

(** R0's [read_spec] at GzStW: musl's read wrapper's frame is 16 bytes. *)
Lemma br_readW : forall rs, 16 <= rs ->
  MgU.GzR.GzReadCallsG.read_spec usegs opsW rs gaddr genvW gframeW gclientW rd_file errno_atW.
Proof.
  intros rs Hrs O X Kx fd Bf w Hfd Hw Hdst Hdisj ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (Hrd & U & -> & -> & -> & Hkx & Hcl) Hlo Hsp Hfc.
  pose proof Henv as [E L].
  destruct (genv_parts c (gclean s) m O sp tp lo E) as (MI & LOSP & ST & errv & ERR).
  destruct (genv_errno c (gclean s) m O sp tp lo E) as [TPv TP164].
  pose proof E as (_ & _ & _ & SPB & _ & _ & _ & LOC & LOG & _).
  set (n := zlen w) in *.
  assert (Hnw : n = zlen w) by reflexivity.
  assert (Hn0 : 0 <= n) by (unfold n, zlen; lia).
  cbn [gsys_read gzopsW]. unfold g_sys_readW. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Gn2]. apply andb_true_iff in G as [Gfd Gn1].
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  apply Z.ltb_lt in Gn1. apply Z.leb_le in Gn2.
  destruct (read_resW s fd n) as [[[r bs] s']|] eqn:ER; [| apply implM_unr].
  apply (implM_pick_z _ _ _ _ _ Bf).
  (* the buffer *)
  pose proof U as [_ WRb]. pose proof WRb as (WB0 & WB1 & _).
  pose proof (wr_at_below usegs m Bf (Z.of_nat (length (gz_bytes w))) MI WRb) as TOP.
  assert (LW : Z.of_nat (length (gz_bytes w)) = n) by (unfold n, zlen, gz_bytes; rewrite length_map; reflexivity).
  rewrite LW in TOP. specialize (TOP Gn1). unfold UTOP in TOP.
  assert (DST : rw_cells usegs m (bv_unsigned (wz Bf)) [CB (Z.to_nat n) (gz_bytes w)]).
  { rewrite unsigned_lit by lia. replace (Z.to_nat n) with (length (gz_bytes w)) by lia. apply rw_cells_of_u8arr. exact U. }
  pose proof (dst_where c (gclean s) sp O X Bf n Hdst
                ltac:(destruct Hcl as [H|[H _]]; [left; exact H| right; exact H])) as WHERE.
  assert (SEP2 : Bf + n <= bv_unsigned sp - 16 \/ bv_unsigned sp <= Bf).
  { destruct WHERE as [(_ & b & Hb & _ & H1 & H2) | (_ & Hc)].
    - destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
      left. lia.
    - destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      + right. lia.
      + destruct (genv_block c (gclean s) m O sp tp lo b2 E ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        left. lia.
      + left. unfold gstatic, GLOBALS_TOP in *. lia. }
  assert (SEP3 : Bf + n <= errno_addr tp \/ errno_addr tp + 4 <= Bf).
  { rewrite TPv. destruct WHERE as [(_ & b & Hb & _ & H1 & H2) | (_ & Hc)].
    - destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
      unfold RERRNO in *. lia.
    - destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      + right. unfold RERRNO, GLOBALS_TOP in *. lia.
      + destruct (genv_block c (gclean s) m O sp tp lo b2 E ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        unfold RERRNO in *. lia.
      + unfold gstatic in Hs. lia. }
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP1 : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  assert (MSPEC := read_spec_n ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz Bf) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                     s9 s10 s11 t3 t4 t5 t6 F fc m fd n (gz_bytes w) errv lo ST DST ERR MI eq_refl eq_refl FD
                     ltac:(lia) ltac:(rewrite unsigned_lit by lia; lia) Hlo16 (or_introl SEP1)
                     ltac:(rewrite unsigned_lit by lia; exact SEP2) ltac:(rewrite unsigned_lit by lia; exact SEP3) TP164).
  rewrite unsigned_lit in MSPEC by lia. unfold GZC_READ.
  apply implM_bind with
    (Q1 := fun _ st ms1 => st = s /\ read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Bf (Z.to_nat n)
                                       (gz_bytes w) errv lo m (rd_ansW r bs) ms1).
  { apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp u Hd. apply dec_rdW_Some in Hd.
    eapply evt_mono; [exact (Hk rsp _ Hd)|]. intros ms' Hp. split; [reflexivity| exact Hp]. }
  intros _ st ms1 (-> & POST).
  apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = s' /\ ms2 = ms1).
  { unfold implM, mput. apply impl_ret_ok. apply evt_done. split; reflexivity. }
  intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & ST'
                    & ANS).
  rewrite Z2Nat.id in MU by lia.
  pose proof (read_resW_ans s fd n r bs s' ltac:(lia) ER) as RA.
  assert (ERR' : exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]).
  { unfold rd_ansW in ANS. destruct (r <? 0); destruct ANS as (_ & EA & _); eexists; exact EA. }
  assert (Ep : gs_p s' = gs_p s /\ gs_fs s' = gs_fs s)
    by (destruct RA as [(_ & _ & ->)|(_ & _ & F1 & F2)]; [split; reflexivity| split; assumption]).
  destruct (genvW_sys_dst c s s' m m' O sp tp lo 16 Bf n X Henv Hlo16 ltac:(lia) Hn0 Hdst Hcl MU WM MI' ST' ERR'
              (proj1 Ep) (proj2 Ep) (read_resW_keep s fd n r bs s' ER)) as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact (keeps_dst c (gclean s) m m' O sp tp lo 16 Bf n Kx E Hlo16 ltac:(lia) Hdisj Hkx MU WM)|].
  cbn [fst snd]. rewrite gzw_wz.
  destruct RA as [(Hr & -> & ->) | (-> & Hle & _ & _)].
  - (* an errno: -1, errno set, the buffer as it was *)
    unfold rd_ansW in ANS |- *. replace (r <? 0) with true in * by (symmetry; apply Z.ltb_lt; lia).
    destruct ANS as (RW & EA & He).
    split; [reflexivity|]. split; [exact Hrd|]. split; [lia|]. split; [intros; lia|].
    intros _. split.
    + unfold errno_atW. rewrite <- TPv. exact EA.
    + split; [exact (u8arr_of_rw_cells usegs m' Bf _ _ RW)|].
      eapply read_resW_nag; [| exact ER].
      split; [exact Hn0|]. apply Z.le_lt_trans with 0x7ffff000; [exact Gn2| reflexivity].
  - (* the bytes read *)
    unfold rd_ansW in ANS |- *. replace (zlen bs <? 0) with false in * by (symmetry; apply Z.ltb_ge; unfold zlen; lia).
    destruct ANS as (RW & EA & Hlb).
    split; [unfold zlen; reflexivity|]. split; [exact (read_resW_rd_file s fd n _ _ s' Hrd ER)|].
    split; [unfold zlen in *; lia|]. split; [| intros; unfold zlen in *; lia].
    intros _. split; [unfold zlen; rewrite length_map; reflexivity|]. split; [exact Hle|].
    split.
    + rewrite gz_bytes_lput0 by (unfold zlen in *; lia).
      pose proof (rw_cells_merge usegs m' Bf [] [CB (length bs) bs; CB (Z.to_nat n - length bs) (skipn (length bs) (gz_bytes w))]
                    [] ltac:(rewrite !app_nil_r; exact RW)) as RW2.
      pose proof (u8arr_of_rw_cells usegs m' Bf _ _ RW2) as U2.
      cbn [cells_bytes cbytes] in U2. rewrite app_nil_r in U2. exact U2.
    + apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
      pose proof (bv_unsigned_in_range _ b) as R8. unfold bv_modulus in R8. cbn in R8. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* __errno_location                                                          *)
(* ------------------------------------------------------------------------- *)

(** R0's [errno_spec] at GzStW: musl's __errno_location (0x25778: [mv a0,tp; addi a0,a0,-164; ret]) returns errno's
    cell and writes nothing, so every part of the world is as it was. *)
Lemma br_errnoW : forall es, MgU.GzR.GzReadCallsG.errno_spec usegs opsW es genvW gframeW errno_atW.
Proof.
  intros es O Kx e ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as [E L]. pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _). subst tp.
  unfold GZC_ERRNO. cbn [gret gzopsW]. apply implM_ret.
  do 3 step.
  apply evt_done.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv|].
  split; [split; [apply g_frame_refl| apply rd_keepW_refl]|].
  split; [intros x _; split; [reflexivity| exact (fun H => H)]|].
  exists RERRNO. split; [apply bv_eq; vm_compute; reflexivity|]. split; exact Hpre.
Qed.

End WithCeiling.
