(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB HarnessWalkS HarnessEpiP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The return address of the harness's gzclose call (the case's target is 0x86c6c). *)
Definition C21_RA : Z := 0x86c74.

(** `ld a0,72(s1); jal gzclose`: a0 the handle read from the frame's cell at sp1 + 72, ra the next instruction. *)
Lemma c21_pre : forall (sp1 f usp lo : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP ->
  evt bsegs (eq (entry_st (wz C21_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc HW_GZCLOSE m))
    (case_st 0x86c6c sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
       m).
Proof.
  intros until m. intros HF LO LOS SPH.
  unfold hframe in HF. unfold case_st, entry_st, HW_GZCLOSE, C21_RA. unfold USTACK_TOP in SPH.
  lstep. zstep. apply evt_done. reflexivity.
Qed.

(** After gzclose's return: `sd zero,72(s1); j 0x874a8`: the handle's frame cell is ZEROED (file = NULL), then the
    join.  (The ASan image cleared the handle's register s10 and stored nothing.) *)
Lemma c21_post : forall (sp1 f usp lo : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists m2 : mem,
      ms = case_st loopP_join sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m2
      /\ munch [(sp1 + 72, sp1 + 80)] m m2 /\ wmono bsegs m m2 /\ mem_inv bsegs m2
      /\ hframe m2 sp1 f (wz 0) w8 j0 j16 j1)
    (case_st C21_RA sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF LO LOS SPH MI.
  unfold hframe in *. unfold case_st, loopP_join, C21_RA. unfold USTACK_TOP in SPH.
  pose proof (munch_refl [(sp1 + 72, sp1 + 80)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact HF].
Qed.

Lemma stk_eq21 : forall (m : mem) lo hi hi', stk bsegs m lo hi -> hi = hi' -> stk bsegs m lo hi'.
Proof. intros m lo hi hi' H E. subst hi'. exact H. Qed.

Lemma size_map_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.

(** The harness's cells lie in the stack from the VLA's base [sp1 - 96] to the entry's sp. *)
Lemma hcells_stk : forall (m : mem) (usp sp1 f file : Z) (lv : bool) (rsav : list word),
  hcellsP m usp sp1 f file lv rsav -> sp1 + 136 <= usp - 104 -> stk bsegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f file lv rsav HC SU.
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & _) & (vb & HV & _) & (jb & H2) & H3 & H4 & _ & _ & _ & (jv & H8) & _).
  pose proof (stk_of_rw_cells bsegs m _ _ H8) as K0.
  pose proof (stk_of_rw_cells bsegs m _ _ H1) as K1.
  pose proof (stk_of_rw_cells bsegs m _ _ HV) as KV.
  pose proof (stk_of_rw_cells bsegs m _ _ H2) as K2.
  pose proof (stk_of_rw_cells bsegs m _ _ H3) as K3.
  rewrite size_map_C8, H4 in K3.
  cbn [cells_size csize Nat.add] in K0, K1, KV, K2.
  rewrite ?Nat.add_0_r, ?Z2Nat.id in K2 by lia.
  assert (E0 : stk bsegs m (sp1 - 96) sp1) by (eapply stk_eq21; [exact K0 | lia]).
  assert (E1 : stk bsegs m sp1 (sp1 + 128)) by (eapply stk_eq21; [exact K1 | lia]).
  assert (EV : stk bsegs m (sp1 + 128) (sp1 + 136)) by (eapply stk_eq21; [exact KV | lia]).
  assert (E2 : stk bsegs m (sp1 + 136) (usp - 104)) by (eapply stk_eq21; [exact K2 | lia]).
  assert (E3 : stk bsegs m (usp - 104) usp) by (eapply stk_eq21; [exact K3 | lia]).
  apply (stk_merge bsegs m _ sp1 _ E0); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 128) _ E1); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 136) _ EV); [| lia].
  exact (stk_merge bsegs m _ (usp - 104) _ E2 E3 ltac:(lia)).
Qed.

Section Case21.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variables (wr_ok rd_eof : St -> Z -> Prop).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** The store's law: [law_A_keep] (the instance's GzBInst/GzEnvB [gA_law_A_keep]). *)
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
(** The temp file's fd facts off any env (HarnessEpiP's [L_rd_env] / [L_wr_env]). *)
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** gzclose's entry and its A statement (S2's refund form), with its credit within the handle's potential and the
    table's entry (HarnessEpiP's CR_CLOSE_A); the NULL handle it leaves has no potential. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Hypothesis PC_CLOSE : pc_of FGzclose = HW_GZCLOSE.
Hypothesis GZCLOSE : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.
Hypothesis HPOTN : hpot None = 0.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The world at the join after gzclose (and a store into the frame at sp1 + 80, if any). *)
Lemma hw_after21 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (s' : St) (m' : mem) (Σ' : rts RT) (m2 : mem) (j0 j16 j1 : list byte)
    (w8 : word),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned None) (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) ERRNO_IV ->
  (exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - (hpot r + cr_of FGzclose) <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzclose)%nat ->
  munch [(sp1 + 72, sp1 + 80)] m' m2 -> wmono bsegs m' m2 -> mem_inv bsegs m2 ->
  hframe m2 sp1 f (wz 0) w8 j0 j16 j1 -> w8 = wz (18446744073709551615 - (f + 64)) ->
  hworldA (S i) (fs ++ [FGzclose]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m2 Σ' None 0 (dp + zlen pre) rest.
Proof using AF LAWS CLAWS PUSH L_csub LV24 LAWK HPOTN.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest s' m' Σ' m2 j0 j16 j1 w8
    HI HW EN' FRM' HE' RAF FRS' CR' SP0' VS' LV' MU2 WM2 MI2 HF2 W8.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & _).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & P7 & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  pose proof LOW as LW. pose proof F3 as F3'.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LW, F3', R0, W0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (SHL : f ≫ 3 + 2147450880 + 32 <= lo).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (O0 : owned None = []) by reflexivity.
  (* errno lies in the image's statics: below the stack, apart from the fake frame and the live chunks
     (HarnessKitEB's [hw_afterEA]) *)
  pose proof errno_below as EBl. pose proof errno_above as EAb.
  pose proof (af_sp0_range RT AF Σ m AR) as (SPR & _).
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRG & _).
  rewrite fs_size_2 in FRG.
  (* the call's frame since the entry, at c *)
  pose proof (P5 c (f, 2%nat) s s' m m' (wz (sp1 - 96)) ERRNO_IV FRM') as FRc.
  assert (FRu : frame c s s' m m' (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m m' (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV);
      [exact FRc | rewrite EUS, EUU; lia | intros x H; exact H]. }
  pose proof (L_trans c s0st s s' m00 m m' (wz usp) ERRNO_IV FR FRu) as FR1.
  (* what the call keeps: above sp, the pushed frame and its shadow (all apart from errno) *)
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (AB : forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x).
  { intros x Hx. apply (L_above _ s s' m m' (wz (sp1 - 96)) ERRNO_IV x FRM'); [rewrite EUS; lia|].
    apply errno_out. right. lia. }
  assert (FK : forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [left; rewrite fs_size_2; lia | apply errno_out; lia]. }
  assert (SF : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  assert (SH : forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [right; rewrite fs_size_2; lia | apply errno_out; right; unfold D_defs.ERRNO_A, D_defs.TP_A; lia]. }
  (* musl's errno: its cell from gzclose's R *)
  pose proof (hcells_afterEA m m' usp sp1 f file _ rsav HC AB FK SH HE' ltac:(lia) ltac:(lia)) as HC1.
  pose proof (hcells_stk m' usp sp1 f file _ rsav HC1 ltac:(lia)) as STKu'.
  (* the store: 8 bytes at sp1 + 72 (the handle's cell, zeroed) *)
  assert (AG2 : forall x : word, ~ (sp1 + 72 <= bv_unsigned x < sp1 + 80) -> m2 x = m' x).
  { intros x Hx. apply MU2. cbn [outside]. split; [lia | exact I]. }
  (* the harness's cells at m2: the frame's run is [HF2] (handle 0, the loop's cell +8 as [W8] says) *)
  destruct HC1 as ((j0' & j16' & j1' & w8' & H1 & _) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                   & (jw & H9w) & (je & H9) & (ve & H10)).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (HC2 : hcellsP m2 usp sp1 f 0 ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav).
  { refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj HF2 (fun _ => W8))))))
              (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
              (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    - apply (rw_cells_agree_nw bsegs m' m2 (sp1 + 128) _ HV). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (sp1 + 136) _ H2). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (usp - 104) _ H3). intros x Hx. apply AG2.
      rewrite size_map_C8, H4 in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 f _ H5). intros x Hx. apply AG2.
      unfold hw_hd in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (f + 32) _ H6). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 _ _ H7). intros x Hx. apply AG2.
      unfold hw_sh in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (sp1 - 96) _ H8). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (f + 64) _ H9w). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 (f + 128) _ H9). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m2 D_defs.ERRNO_A _ H10). intros x Hx. apply AG2.
      cbn [cells_size csize Nat.add] in Hx. lia. }
  (* the stack at m2 *)
  assert (STK2 : stk bsegs m2 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m' m2 lo (sp1 - 96) STK' MU2 WM2). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (STK2u : stk bsegs m2 lo usp)
    by exact (stk_merge bsegs m2 _ (sp1 - 96) _ STK2 (hcells_stk m2 usp sp1 f 0 _ rsav HC2 ltac:(lia)) ltac:(lia)).
  (* env at c at the entry's sp (law_pop), across the store (law_A_keep at the entry state) *)
  pose proof EN' as (ENV' & TP' & OWN' & ICL' & IFR' & LEN'').
  pose proof (P4 c (f, 2%nat) s' m' _ _ tp lo ENV') as ENc'.
  assert (ENu : env c s' m' (owned None) (wz usp) tp lo).
  { apply (L_pop c s' m' (owned None) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc' (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu']. }
  assert (EAu : envA Σ' c s' m' (owned None) (wz usp) tp lo).
  { refine (conj ENu (conj TP' (conj OWN' (conj _ (conj _ _))))).
    - rewrite P1 in ICL'. exact ICL'.
    - intros e He. apply IFR'. rewrite P2. right. exact He.
    - rewrite P1 in LEN''. exact LEN''. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned None)) (bv_unsigned a) -> m2 a = m' a).
  { intros a H0 _ _. rewrite EUU in H0. apply AG2.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0); lia. }
  destruct (LAWK Σ0 Σ' c s0st m00 [] (wz usp) tp lo s' m' m2 (owned None) (wz usp) E0 A0 ltac:(lia) EAu AR' KEEP WM2 MI2
              ltac:(rewrite EUU; exact STK2u)) as [ENu2 FRst].
  assert (ENs2 : env c s' m2 (owned None) (wz (sp1 - 96)) tp lo).
  { apply (L_push c s' m2 m2 (owned None) (wz usp) (wz (sp1 - 96)) tp lo ENu2);
      [rewrite EUS, EUU; lia | apply munch_refl | apply wmono_refl | exact MI2]. }
  assert (ENp2 : env (cl_push c (f, 2%nat)) s' m2 (owned None) (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 2%nat) s' m2 (owned None) (wz (sp1 - 96)) tp lo ENs2); cbn [fst snd]; rewrite ?fs_size_2;
      [lia | rewrite O0; constructor |].
    exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity))). }
  assert (EN2 : envA Σ' (cl_push c (f, 2%nat)) s' m2 (owned None) (wz (sp1 - 96)) tp lo)
    by exact (conj ENp2 (conj TP' (conj OWN' (conj ICL' (conj IFR' LEN''))))).
  pose proof (L_mono c s' s' m' m2 (wz usp) (wz usp) [] ERRNO_IV FRst ltac:(lia) (fun x _ => I)) as FRst'.
  pose proof (L_trans c s0st s' s' m00 m' m2 (wz usp) ERRNO_IV FR1 FRst') as FR'.
  (* ART after the store: stack above lo *)
  assert (AR2 : ART RT Σ' m2).
  { apply (ART_of_munch RT AF Σ' m' m2 [(sp1 + 72, sp1 + 80)] lo AR'); [rewrite SP0', SP0; exact LOW | exact MU2 | exact WM2 |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  (* the input left: the call keeps it (a client buffer), the store lies above lo *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m2 x = m x).
  { intros x Hx. rewrite AG2 by lia. destruct (INC ltac:(lia)) as (p & n & IN & P1' & P2').
    pose proof EN as (_ & _ & _ & ICL0 & _).
    assert (IN0 : In (p, n) (rt_live RT Σ)) by (apply ICL0; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR IN0) as (_ & _ & LR).
    apply (L_ckeep _ s s' m m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) x FRM' CLs); [lia|].
    apply errno_out. lia. }
  pose proof (L_cfr _ s s' m m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (DA' : bytes_at bsegs m2 (dp + zlen pre) (gz_bytes rest) /\ (0 < zlen rest -> acc bsegs m2 (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL'; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m2 (dp + zlen pre) rest p n DATA KP AR2 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m2 (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  assert (GZF2 : gzf s' m2 0 None) by (split; [reflexivity | intros g HH; discriminate HH]).
  refine (conj E0 (conj A0 (conj FR' (conj EN2 (conj GZF2 (conj _ (conj _ (conj HC2
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR2 (conj MI2 (conj STK2 (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ (conj LVS (conj C0 sz_ok_none))))))))))))))))))))))))))))))))))))))))).
  - intros g HH; discriminate HH.
  - intros g HH; discriminate HH.
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite FRS', FRS. reflexivity.
  - rewrite SP0', SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of FGzclose + 0)), HPOTN. lia.
  - pose proof (LV24 FGzclose). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

(** Case 21, gzclose(file); file = NULL. *)
Lemma case21A : case_stmtA 21.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 21)) with (wz 0x86c6c) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzclose ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (b :: d') FGzclose ltac:(lia) HW) as BCr.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _ & _ & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j16 & j1 & w8 & FR1 & L8) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve0 & ENO0)).
  (* the loop's cell +8 holds ~(f + 64): the operation's byte [b] is input, so [hcellsP]'s live8 holds (the kit's
     premise `0 < zlen (.. ++ rest)`, discharged from the case's own input) *)
  assert (W8 : w8 = wz (18446744073709551615 - (f + 64))).
  { apply L8. assert (Z1 : 0 < zlen (b :: d')) by (unfold zlen; cbn [length]; lia).
    rewrite (proj2 (Z.ltb_lt 0 (zlen (b :: d'))) Z1). reflexivity. }
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof LOW as LW. unfold STACK_WIN in LW.
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (LOB : 0x7fff7f800000 <= lo) by lia.
  assert (SPH : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia).
  assert (ROOM0 : gz_room r 0).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  assert (RDE : forall g, r = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g))
    by (intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ (proj1 EN))).
  assert (WRF : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN))).
  pose proof (CR_CLOSE_A r ROOM0 MOK API) as CC.
  cbn [dec_op_body fst snd run_op_p run_op calls_of].
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  change (b :: d') with ([b] ++ d') in HW.
  rewrite GBIND, GRET.
  (* the walk to gzclose's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. apply (c21_pre sp1 f usp lo (wz file) w8 j0 j16 j1); first [exact FR1 | lia]. }
  intros c1 HA1.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & E1 & HA1'). clear HA1. subst ms1.
  pose proof (GZCLOSE r file ROOM0 MOK API) as CON.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact CON. }
  { exact EN. }
  { exact (conj (conj GZF eq_refl) (conj RDE (conj WRF (ex_intro _ ve0 ENO0)))). }
  { constructor. }
  { exact SKB. }
  { exact AL. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact AR. }
  { exact COK. }
  { eapply hw_ceilA. exact HW. }
  { exact BF. }
  { lia. }
  { exact BL. }
  { rewrite PC_CLOSE. exact HA1'. }
  intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK').
  cbv beta.
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA'.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & _ & (RES' & RNG' & NONE' & ENO')).
  cbn [ms_mem] in AFT. rewrite NONE' in EN'.
  (* the handle is gone, so the refund is 0; the cost is within its potential and the table's entry (CR_CLOSE_A) *)
  rewrite NONE' in CR'. cbn [cr_backo] in CR'.
  assert (CR'' : rt_credit RT Σ - (hpot r + cr_of FGzclose) <= rt_credit RT Σ') by lia.
  destruct x as [xh xr]. cbv iota.
  pose proof AFT as (_ & MI' & _).
  (* the frame's cells across the call (above sp) *)
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (FR1' : hframe m' sp1 f (wz file) w8 j0 j16 j1).
  { unfold hframe. apply (rw_cells_agree_nw bsegs m m' sp1 _ FR1). intros y Hy.
    pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _ & _).
    cbn [cells_size csize Nat.add] in Hy.
    apply (L_above _ s s' m m' (wz (sp1 - 96)) ERRNO_IV y FRAME'); [rewrite EUS; lia|].
    apply errno_out. right. unfold D_defs.ERRNO_A, D_defs.TP_A. lia. }
  (* the return walk: the handle's cell zeroed, then the join *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
    [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
  { intros ms <-. rewrite (ret_pc_even C21_RA) by (unfold C21_RA; lia).
    eapply (c21_post sp1 f usp lo (wz file) w8 j0 j16 j1); first [exact FR1' | exact MI' | lia]. }
  intros c2 Hc2.
  destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & HF2) & Hc3). clear Hc2.
  pose proof (hw_after21 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp [b] d' s' m' Σ' m2 j0 j16 j1
                w8 ltac:(lia) HW EN' FRAME' ENO' AFT FRS' CR'' SP' VS' LV' MU2 WM2 MI2 HF2 W8) as HW2.
  replace (S (1 - k)) with (2 - k)%nat in HW2 by lia.
  change (zlen [b]) with 1 in *.
  eapply (join_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
            cr_of hpot); [exact HW2 | eassumption | split; intros g HH; discriminate HH |].
  eapply asta_mono; [exact (asta_true RT Σ' _ _ c2 Hc3) |].
  intros ms E. subst ms. unfold case_st. reflexivity.
Qed.

End Case21.
