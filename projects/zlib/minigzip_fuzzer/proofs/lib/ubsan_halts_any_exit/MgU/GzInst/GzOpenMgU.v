(** * MgU.GzInst.GzOpenMgU — gz_open's open() in minigzip's UBSan image MU:    's __wrap_open (       , 2026-11-04;
      TL 07:38Z item 1; a port of        's GzInst/GzOpenMg)
(*         (TL 07:38Z item 1, 2026-11-04): ported to minigzip's UBSan image MU by                    usegs,
   gzio_callee_pc_u,        's MgU twins of the image-bound modules, GzU's UCallees / UGzLibP cspecs.  NEW. *)

    At MU, [gzio_callee_pc_u COpen] is __wrap_open (0x25110), which opens [seal path]
    ([MgU.GzH.MuslSealMg.wrap_open_spec],        's MU twin).  The model's open is GzStW's [g_sys_openW] at
    [sealZ path]: [gzopsMg] is [gzopsW] with that one field changed (the same record as GzInst/GzOpenMg's).
    - [open_coreMg]: GzBridgesOW's open_coreW at the wrapper: stack 192 (80, then musl open's 112), and the path's
      slack, which seal_path's strchr reads word by word;
    - [open_place_sepMg]: the separations from the places [GzP.GzLibP.str_home] names, for the path, its NUL and
      the rest of the aligned word holding the NUL (rodata ends at 0x2f000 at MU, BrSnprintfU's [ro_addr_low]);
    - [br_openMg]: [GzU.UCallees.open_cspec] (with its [str_slack], fix9, added to UCallees in this handback) at MU's
      GzEnvW for [gzopsMg].
    - [genv_ssp_u]: GzBridgesF's [genv_ssp] at MU's genv. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Z_dview Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UGzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC3 Require BrSnprintfU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzGhost GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzBrLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* Real copies (GzEnvWT / GzBridgesOW need GzMem, which needs gzio's harness, absent from minigzip's image):
   [ghost_keep_gclean], [open_rd_keepW] from GzBridgesOW; [loc_cell_gframe] from GzEnvWT; [genvW_post_gen] from
   GzBridgesOW.  Same statements, same proofs. *)

(** Between cleaned ghosts nothing of GzSt's ghost_keep can fail: neither has a fd. *)
Lemma ghost_keep_gclean : forall s s', ghost_keep (gclean s) (gclean s').
Proof.
  intros s s'. split; intros fd _.
  - intros p off E. unfold gfd in E. cbn in E. discriminate E.
  - intros W. unfold is_wfd, gfd in W. cbn in W. discriminate W.
Qed.

(** An open GzStW lets through (no fd names the path) keeps every fd that reads a held file reading it. *)
Lemma open_rd_keepW : forall p fl s,
  open_guardW s p fl = false -> open_okb s p fl = true ->
  fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None ->
  rd_keepW s (open_ghost p fl (bv_unsigned (alloc_fd (gs_fds s))) s).
Proof.
  (* #2049 (       m2): [rd_file] holds of every fd (an inode always has bytes; GzM/MReadG p6g3), so
     [rd_keepW] holds of every pair of ghosts *)
  intros p fl s G OK Free fd' H i off E. reflexivity.
Qed.

(**    's seal on the model's path (a list of byte values) *)
Definition sealZ (path : list Z) : list Z := if MgU.GzH.MuslSealMg.sealb (bytes_of path) then skipn 5 path else path.

Lemma skipn_map_mg : forall {A B} (f : A -> B) n l, skipn n (map f l) = map f (skipn n l).
Proof.
  intros A B f n. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; [reflexivity|]. cbn [skipn map]. apply IH.
Qed.

Lemma bytes_of_sealZ : forall path, bytes_of (sealZ path) = MgU.GzH.MuslSealMg.seal (bytes_of path).
Proof.
  intros path. unfold sealZ, MgU.GzH.MuslSealMg.seal. destruct (MgU.GzH.MuslSealMg.sealb (bytes_of path)); [|reflexivity].
  unfold bytes_of. symmetry. apply skipn_map_mg.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzBridgesF's [genv_ssp] at MU: the stack guard and its GOT slot, from mallocng's globals. *)
Lemma genv_ssp_u : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  rw_cells usegs m got_ssp [C8 (wz ssp_guard)] /\ exists canary, rw_cells usegs m ssp_guard [C8 canary].
Proof.
  intros c s m O sp tp lo ((st & LB0 & _ & _ & REP & _) & _).
  destruct REP as (_ & _ & GLOB & _). destruct GLOB as (_ & _ & _ & GOT & SSP).
  split; [exact GOT| eexists; exact SSP].
Qed.

(** GzBridgesF's [impl_ebind_enode_inv] at MU: a node and a continuation, the node at the call's syscall, the
    continuation's [impl] on each decoded answer. *)
Lemma impl_ebind_enode_inv_u : forall {A B} n (pl : resp -> option A) (f : A -> itree node (exc B))
    (Q : B -> machine_state -> Prop) ms,
  impl usegs (at_node usegs) (ebind (enode n pl) f) (epost Q) ms ->
  evt usegs (fun ms1 => at_node usegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl usegs (at_node usegs) (f a) (epost Q) (nret ms1 rsp)) ms.
Proof.
  intros A B n pl f Q ms H. cbn [impl ebind bind enode] in H. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp a E. specialize (Hk rsp). rewrite E in Hk. exact Hk.
Qed.

(** The locale cell is a static of the caller's ([gstatic]), so GzEnv's frame keeps it. *)
Lemma loc_cell_gframe : forall c s s' m m' sp, gframe c s s' m m' sp [] -> loc_cell m -> loc_cell m'.
Proof.
  intros c s s' m m' sp [F _] L. unfold loc_cell in *. apply (MgU.P.Z_dview.rw_cells_agree m m' _ _ L).
  intros a Ha. cbn [cells_size csize] in Ha.
  apply (F a); [unfold LOCALE_CELL, RATP in Ha; lia| | exact I].
  right; right. unfold gstatic, LOCALE_CELL, RATP, MgU.P.Z_drep.RELRO_LO, MgU.P.Z_drep.RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, RCTX, RERRNO,
    RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *. lia.
Qed.

(** GzEnv's post at the cleaned ghosts read at GzEnvW: any [st] that keeps [s]'s read fds. *)
Lemma genvW_post_gen : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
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

(** [GzBridgesF.open_gz_post] for the wrapper's post (its frame 192). *)
Lemma open_gz_postMg : forall {A} (r : A) (O : list (gptr * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 192 -> frm0 fc -> O' r = O ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH.MuslSys.open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  ((3 <= v <= 4096 \/ -4095 <= v <= -1) -> forall m', R r s' m' (cret v)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) O' R r s' ms1.
Proof.
  intros A r O O' R c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc HO Hp Hg POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR' & RANGE).
  destruct (genv_sys c s s' m m' O sp tp lo 112 Henv ltac:(lia) ltac:(lia) MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg)
    as [Henv' Hfr'].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr'|]. split; [exact (keeps_sys c s m m' O sp tp lo 112 Henv ltac:(lia) MU WM)| apply HR; exact RANGE].
Qed.

(** The path's places [GzP.GzLibP.str_home] names keep the path, its NUL and the [k] bytes to the end of the aligned
    word holding the NUL off the wrapper's 192 bytes below sp and off errno: an owned allocation ends at or below lo,
    and lo and sp - 192 are 8-aligned bounds; read-only bytes end below 0x2c000; the caller's frame is at sp or
    above. *)
Lemma open_place_sepMg : forall c s m O sp tp lo P path k,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 192 -> bv_unsigned sp mod 16 = 0 ->
  bytes_at usegs m P (gz_bytes (path ++ [0])) ->
  ((exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n) \/ ro_bytes usegs P (gz_bytes (path ++ [0]))
   \/ bv_unsigned sp <= P) ->
  0 <= k < 8 -> (P + zlen path + 1 + k) mod 8 = 0 ->
  1 <= P
  /\ (P + zlen path + 1 + k <= bv_unsigned sp - 192 \/ bv_unsigned sp <= P)
  /\ (P + zlen path + 1 + k <= RERRNO \/ RERRNO + 4 <= P).
Proof.
  intros c s m O sp tp lo P path k Henv Hlo Hsp CB HOME Hk Hal.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. unfold gz_bytes in CBB. rewrite length_map, length_app in CBB.
  cbn [length] in CBB. unfold zlen in *.
  destruct HOME as [(p & n & Hpn & Hp & Hn) | [RO | Hab]].
  - destruct (genv_block c s m O sp tp lo (oblock (p, n)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpn)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp. rewrite Hp in B0, B2, B3.
    unfold RERRNO, GLOBALS_TOP in *. Z.div_mod_to_equations. lia.
  - assert (LAST : nth_error (gz_bytes (path ++ [0])) (length path) = Some (Z_to_bv 8 0))
      by (unfold gz_bytes; rewrite map_app, nth_error_app2 by (rewrite length_map; lia);
          rewrite length_map, Nat.sub_diag; reflexivity).
    destruct (ro_bytes_nth _ _ _ _ _ RO LAST) as [_ HR].
    pose proof (MgU.GzC3.BrSnprintfU.ro_addr_low (P + Z.of_nat (length path)) ltac:(lia) HR) as HL.
    pose proof (ro_nz P _ RO ltac:(unfold gz_bytes; destruct path; cbn; discriminate)) as HZ.
    unfold RERRNO, GLOBALS_TOP in *. Z.div_mod_to_equations. lia.
  - unfold RERRNO, GLOBALS_TOP in *. lia.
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

(** GzStW's record with the sealed open *)
Definition gzopsMg : gz_ops (M GSt) gptr DS IS :=
  @mkGzOps (M GSt) gptr DS IS (@mret GSt) (@mbind GSt) (@munr GSt)
    g_malloc g_free g_fresh g_sys_writeW g_sys_readW g_sys_lseekW g_sys_close
    (fun path fl md => g_sys_openW (sealZ path) fl md) g_sys_fcntl
    strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end.

Variable cstk : gz_callee -> Z.
Hypothesis CSTK_OPEN : 192 <= cstk COpen.

(** GzBridgesOW's open_coreW at    's wrapper: the machine opens [seal (bytes_of path)], the model
    [g_sys_openW (sealZ path)]. *)
Lemma open_coreMg : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool) (slack : list byte),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract usegs genvW gframeW (gzio_callee_pc_u COpen) (cstk COpen) O
    (c_open gzopsMg path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr usegs m P path /\ 1 <= P
       /\ bytes_at usegs m (P + zlen path + 1) slack /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length slack)
       /\ (P + zlen path + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 192 \/ bv_unsigned sp <= P)
       /\ (P + zlen path + 1 + Z.of_nat (length slack) <= RERRNO \/ RERRNO + 4 <= P)
       /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb slack Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo [Henv L] ((CB & CF) & P1 & SLB & SLP & SEPF & SEPE & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  subst a0 a1 a2.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  destruct (genv_ssp_u c (gclean s) m O sp tp lo Henv) as [GOT (canary & SSP)].
  assert (Hlo192 : lo <= bv_unsigned sp - 192) by lia.
  assert (Hlo112 : lo <= bv_unsigned sp - 112) by lia.
  unfold zlen in SEPF, SEPE, SLB, SLP. rewrite gz_bytes_nul in CB.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. rewrite length_app in CBB. cbn [length] in CBB.
  assert (LEN : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  assert (STR : bytes_at usegs m P (bytes_of path ++ Z_to_bv 8 0 :: slack)).
  { replace (bytes_of path ++ Z_to_bv 8 0 :: slack) with ((bytes_of path ++ [Z_to_bv 8 0]) ++ slack)
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app. split; [exact CB|]. rewrite length_app, LEN. cbn [length].
    replace (P + Z.of_nat (length path + 1)) with (P + Z.of_nat (length path) + 1) by lia. exact SLB. }
  set (fl := gz_oflag md cl ex nb) in *.
  (* release build (mgz-w r10, class (i)): no     wrapper; gz_open calls musl's open itself (GzBridgesF's open_core
     pattern), and the model's [sealZ path] is the path (MgU.GzH.MuslSealMg.sealb is false). *)
  assert (MSPEC := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH.MuslSys.open_spec ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz fl)
                     (wz 438) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (bytes_of path) fl errv
                     canary lo
                     (gz_oflag_open_words md cl ex nb Hmd) ST ltac:(rewrite unsigned_lit by lia; exact CB)
                     (no_nul_bytes path CF) ERR GOT SSP MI eq_refl Hlo112
                     ltac:(left; rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; lia)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN, TPv; lia)
                     ltac:(unfold ssp_guard, GLOBALS_TOP in *; lia)
                     ltac:(rewrite TPv; unfold RERRNO, ssp_guard; lia)
                     ltac:(rewrite TPv; unfold RERRNO, got_ssp; lia) TP164).
  unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH.MuslSys.open_tree in MSPEC.
  replace (bytes_of path) with (bytes_of (sealZ path)) in MSPEC
    by (unfold sealZ, MgU.GzH.MuslSealMg.sealb; reflexivity).
  replace (Z.lor fl 32768) with (Z.lor fl O_LARGEFILE) in MSPEC by reflexivity.
  change (Z_to_bv 64 (symaddr Symbols.Ubsan.s_open)) with (wz (gzio_callee_pc_u COpen)) in MSPEC.
  pose proof (impl_ebind_enode_inv_u _ _ _ _ _ MSPEC) as MS1. clear MSPEC.
  set (POST := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH.MuslSys.open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 F fc errv lo m) in *.
  set (cont := fun v : Z => if (0 <=? v) && cloexec fl
                            then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ : Z => Ret (Ok v))
                            else Ret (Ok v)) in MS1.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzopsMg].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ rd_keepW s st /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl usegs (at_node usegs) (cont v) (epost POST) ms1).
  2:{ intros v st ms1 (Hp' & Hk & Hfd & Hc). unfold cont in Hc.
      change (negb (Z.land fl O_CLOEXEC =? 0)) with (cloexec fl).
      destruct ((0 <=? v) && cloexec fl) eqn:Ecl.
      - apply andb_true_iff in Ecl as [E0 _]. apply Z.leb_le in E0. specialize (Hfd E0).
        pose proof (impl_ebind_enode_inv_u _ _ _ _ _ Hc) as Hc2.
        apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt usegs (POST v) ms2).
        + unfold g_sys_fcntl. replace ((F_SETFD =? F_SETFD) && fd_rangeb v) with true
            by (unfold fd_rangeb; rewrite Z.eqb_refl; cbn [andb]; symmetry; apply andb_true_iff;
                split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
          apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt usegs (POST v) ms2);
            [| intros _ st2 ms2 [-> HE]; apply implM_ret; apply evt_done; split; [reflexivity| exact HE]].
          apply implM_sys. eapply evt_mono; [exact Hc2|]. intros ms2 [Hat Hk2]. split; [exact Hat|].
          intros rsp a Ha. apply evt_done. split; [reflexivity| exact (Hk2 rsp a Ha)].
        + intros _ st2 ms2 [-> HE]. apply implM_ret. eapply evt_mono; [exact HE|]. intros ms3 Hp3.
          eapply genvW_post_gen; [exact L| exact Hk| intros ? ? H; exact H|].
          apply (open_gz_postMg _ O (fun _ => O) _ c (gclean s) (gclean st) m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                   s7 s8 s9 s10 s11 F fc errv ms3 Henv Hlo192 Hfc eq_refl Hp' (ghost_keep_gclean s st) Hp3).
          intros RANGE m'. exact (open_res_ok v RANGE).
      - apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ ms2 = ms1);
          [apply implM_ret; apply evt_done; split; reflexivity|].
        intros _ st2 ms2 [-> ->]. apply implM_ret.
        assert (HE : evt usegs (POST v) ms1) by exact Hc.
        eapply evt_mono; [exact HE|]. intros ms3 Hp3.
        eapply genvW_post_gen; [exact L| exact Hk| intros ? ? H; exact H|].
        apply (open_gz_postMg _ O (fun _ => O) _ c (gclean s) (gclean st) m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 F fc errv ms3 Henv Hlo192 Hfc eq_refl Hp' (ghost_keep_gclean s st) Hp3).
        intros RANGE m'. exact (open_res_ok v RANGE). }
  unfold g_sys_openW. apply implM_get_bind. cbv beta zeta.
  destruct (open_guardW s (bytes_of (sealZ path)) (Z.lor fl O_LARGEFILE)) eqn:G; [apply implM_unr|].
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s
             /\ (v < 0 \/ (v = bv_unsigned (alloc_fd (gs_fds s))
                          /\ open_okb s (bytes_of (sealZ path)) (Z.lor fl O_LARGEFILE) = true
                          /\ fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None))
             /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl usegs (at_node usegs) (cont v) (epost POST) ms1).
  - apply implM_sys. eapply evt_mono; [exact MS1|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_open_g_Some _ _ _ _ Hd) as [Hd' Hv].
    apply evt_done. split; [reflexivity|]. split; [exact Hv|]. split; [| exact (Hk rsp v Hd')].
    intros H0. destruct (dec_rz_Some _ _ _ Hd') as [(e & _ & -> & He) | (_ & Hok & _)]; [lia|].
    unfold fd_ok in Hok. apply andb_true_iff in Hok as [K1 K2]. apply Z.leb_le in K1. apply Z.leb_le in K2. lia.
  - intros v st ms1 (-> & Hv & Hfd & Hc). destruct (0 <=? v) eqn:E0.
    + apply Z.leb_le in E0. destruct Hv as [Hv | (Ev & OK & Free)]; [lia|].
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = open_ghost (bytes_of (sealZ path)) (Z.lor fl O_LARGEFILE) v s /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [rewrite Ev; exact (open_rd_keepW _ _ s G OK Free)|].
      split; [exact Hfd| exact Hc].
    + apply implM_ret. apply evt_done. split; [reflexivity|]. split; [apply rd_keepW_refl|].
      split; [exact Hfd| exact Hc].
Qed.

(** [GzU.UCallees.open_cspec] at GzEnvW for the sealed open: the path in any place [str_home] names, its slack cut
    to the aligned word holding the NUL. *)
Lemma br_openMg : UCallees.open_cspec gzopsMg cstk gaddr genvW gframeW.
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo HW (CS & HOME & (sl & SLB & SLP) & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  pose proof HW as [Henv _].
  set (k := (- (P + zlen path + 1)) mod 8) in *.
  assert (Hk : 0 <= k < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hk8 : (P + zlen path + 1 + k) mod 8 = 0) by (subst k; Z.div_mod_to_equations; lia).
  destruct (open_place_sepMg c (gclean s) m O sp tp lo P path k Henv ltac:(lia) Hsp (proj1 CS) HOME Hk Hk8)
    as (P1 & SEPF & SEPE).
  rewrite <- (firstn_skipn (Z.to_nat k) sl) in SLB. apply bytes_at_app in SLB as [SLB' _].
  assert (LS : Z.of_nat (length (firstn (Z.to_nat k) sl)) = k) by (rewrite length_firstn; lia).
  apply (open_coreMg O P path md cl ex nb (firstn (Z.to_nat k) sl) Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo HW); [| exact Hlo | exact Hsp | exact Hfc].
  cbv beta. rewrite LS.
  refine (conj CS (conj P1 (conj SLB' (conj _ (conj SEPF (conj SEPE (conj Ha0 (conj Ha1 Ha2)))))))). lia.
Qed.

End WithCeiling.
