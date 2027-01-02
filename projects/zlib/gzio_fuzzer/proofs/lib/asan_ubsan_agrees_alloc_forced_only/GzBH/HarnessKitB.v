(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessKitB — what the HWALK cases that call a gz function share, on gzio_fuzzer's PATCHED ASan harness
    (plain GzH/HarnessKit's shape)

    A case runs from its target to the join or the exit ([HarnessDefsP.case_stmtA]).  A case that calls a gz
    function takes the call's premises from the world at the case, the call's post from its A contract
    ([GzContractsB.call_contract_A]), and gives the world back at one more operation done.
    - [hw_call_preA]: the call's premises from the world at the case (its env at the pushed client
      [cl_push c (f, 1)], the handle, the stack, ART, [call_okA], [call_budgetsA]'s fake-frame / credit / live room).
      [hw_ceilA]: kit (e2)'s ceiling premise at the harness's sp, from hworldA's VLA-shadow conjuncts ([ceil_vlaA]).
    - [hw_afterA]: the world at one more operation done, from a call's post that writes no client memory (X = []):
      the frame since the entry at [c] (cl_push_laws' frame out, law_frame_mono / law_frame_trans), the harness's
      cells ([hcells_afterA]: law_frame_above above sp, cl_push_laws' kept frames for the fake frame and its shadow,
      law_client_keep for musl's errno),
      the input ([input_afterA]: law_client_keep, and its shadow from ART at the new state and the client chunk it
      lies in), the runtime counters.
    - [join_afterA] / [join_stopA]: at_joinA's join and exit branches from that world.
    - The handle after an API call ([res_file] / [gz_step]): [gzf_afterA], [mode_afterA], [hroom_afterA] (plain
      HarnessKit's lemmas at [bsegs]).
    - [call_branchA]: a whole case of one call: from the case's world, a walk to the callee's entry, the callee's
      [gz_contract_A] (no caller buffer write, X = []) and a walk from its return to the join, or to the exit when
      the model's [stop x] (`bltz a0, 0x8722c`), to [at_joinA] for the model [mbind act kont] with
      [kont x = mret (hd x, stop x)] (cases 4, 9, 16; shape 2).  [call_joinA]: the same when the
      harness drops the result (stop = false; shape 1, `ld a0,80(s1); jal F; j 0x86e18`; case 10).
      [res_api_afterA] / [res_same_afterA] give their [R] premise for the two usual posts. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzPotA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessDefsP.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section HandleA.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (St := St)).
Local Notation res_file := (res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (St := St)).

Lemma gz_room_monoA : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

(** After an API call ([res_file] and [gz_step]): the handle is still at [file]; NULL stays NULL. *)
Lemma gzf_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) (r : option G * Z) a0' kk,
  gzf s m file f -> res_file file r s' m' a0' -> gz_step f (fst r) kk -> gzf s' m' file (fst r).
Proof.
  intros s m s' m' file f r a0' kk GZ [_ RF] [LIVE _]. revert RF LIVE. destruct (fst r) as [g'|]; intros RF LIVE.
  - exact RF.
  - rewrite (LIVE eq_refl) in GZ. destruct GZ as [R0 _].
    split; [exact R0 | intros g HH; discriminate HH].
Qed.

Lemma live_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) g',
  gzf s m file f -> gzf s' m' file f' -> f' = Some g' -> exists g, f = Some g.
Proof.
  intros s m s' m' file f f' g' GZ GZ' E. destruct f as [g|]; [exists g; reflexivity|].
  exfalso. destruct GZ as [R0 _]. destruct GZ' as [_ B]. destruct (B g' E) as (_ & FP & _).
  unfold gzf_rel in R0. cbn in R0. lia.
Qed.

Lemma mode_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> mode_ok f -> mode_ok f'.
Proof.
  intros s m s' m' file f f' kk GZ GZ' [_ STEP] MOK g' Hg'.
  destruct (live_afterA _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [EM _]. rewrite EM. exact (MOK g Hg).
Qed.

(** The room above, across a call: [gz_used] grows by at most the call's [kk]. *)
Lemma room_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_room f (a + kk) -> a + kk <= POS_MAX ->
  gz_room f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] ROOM HA g' Hg'.
  destruct (live_afterA _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [_ EU]. specialize (ROOM g Hg). unfold gz_used in EU. lia.
Qed.

(** The lower room: [x.pos] drops by at most one below min(0, old). *)
Lemma low_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_lowP f (a + 1) -> gz_lowP f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] LOW g' Hg'.
  destruct (live_afterA _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as (_ & _ & _ & EL). specialize (LOW g Hg). lia.
Qed.

(** The room at the join, from the room at the case and the call's step (by at most [kk] <= 2^32). *)
Lemma hroom_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk (k : nat),
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> 0 <= kk <= 2 ^ 32 ->
  croomP k f -> hroomP k f'.
Proof.
  intros s m s' m' file f f' kk k GZ GZ' STEP HK (ROOM & LOW & KB). unfold hroomP.
  split; [| exact (low_afterA _ _ _ _ _ _ _ _ _ GZ GZ' STEP LOW)].
  eapply room_afterA; [exact GZ | exact GZ' | exact STEP | |].
  - eapply gz_room_monoA; [| exact ROOM]. lia.
  - assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (E62 : POS_MAX = 4611686018427387904) by reflexivity. rewrite ?E61, ?E32, ?E62 in *. lia.
Qed.

Local Notation res_api := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (St := St)).
Local Notation res_same := (res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (St := St)).

(** [call_joinA]'s [R] premise for an API post ([res_api], the handle is [fst r]) and for a query ([res_same], the
    handle unchanged). *)
Lemma res_api_afterA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) kk (r : option G * Z) a0',
  gzf s m file f -> res_api f kk file r s' m' a0' -> gzf s' m' file (fst r) /\ gz_step f (fst r) kk /\ api_ok (fst r).
Proof.
  intros s m s' m' file f kk r a0' GZ (RF & _ & STEP & API).
  split; [exact (gzf_afterA s m s' m' file f r a0' kk GZ RF STEP) | split; [exact STEP | exact API]].
Qed.


(** The handle's potential across a call whose post keeps it ([GzAW/GzPotA.pot_keep]; the amortized
    tally), for any [pot] with [GzPotA.pot_keep_le]'s law (the instance's [cr_potw]): the call's step and the handle
    relation give the liveness [pot_keep_le] asks. *)
Lemma pot_stepA : forall (pot : option G -> Z) (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk,
  (forall f0 f1, pot_keep f0 f1 -> (f1 = None -> f0 = None) -> (forall g', f1 = Some g' -> exists g, f0 = Some g) ->
     pot f1 <= pot f0) ->
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> pot_keep f f' -> pot f' <= pot f.
Proof.
  intros pot s m s' m' file f f' kk HK GZ GZ' STEP PK.
  apply HK; [exact PK | exact (proj1 STEP) | intros g' E; exact (live_afterA s m s' m' file f f' g' GZ GZ' E)].
Qed.

Lemma res_api_potA : forall (pot : option G -> Z) (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) kk
    (r : option G * Z) a0',
  (forall f0 f1, pot_keep f0 f1 -> (f1 = None -> f0 = None) -> (forall g', f1 = Some g' -> exists g, f0 = Some g) ->
     pot f1 <= pot f0) ->
  gzf s m file f -> res_api f kk file r s' m' a0' -> pot_keep f (fst r) -> pot (fst r) <= pot f.
Proof.
  intros pot s m s' m' file f kk r a0' HK GZ (RF & _ & STEP & _) PK.
  exact (pot_stepA pot s m s' m' file f (fst r) kk HK GZ (gzf_afterA s m s' m' file f r a0' kk GZ RF STEP) STEP PK).
Qed.

(** A write handle's size bound ([GzAW/GzSzA.sz_ok]) across a call whose post keeps the handle's fields
    ([GzPotA.pot_keep]: the read side), a live handle staying live. *)
Lemma pot_keep_szA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G),
  gzf s m file f -> gzf s' m' file f' -> pot_keep f f' -> sz_ok f -> sz_ok f'.
Proof.
  intros s m s' m' file f f' GZ GZ' PK SZ g' E' W'.
  destruct (live_afterA s m s' m' file f f' g' GZ GZ' E') as (g & E).
  assert (H_mode : g_mode g' = g_mode g) by exact (proj1 (PK g g' E E')).
  assert (W : g_mode g = GZ_WRITE) by (rewrite <- H_mode; exact W').
  destruct (pot_keep_size f f' g g' PK E E' W) as (_ & ES & EP). rewrite ES, EP. exact (SZ g E W).
Qed.

Lemma res_api_szA : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) kk (r : option G * Z) a0',
  gzf s m file f -> res_api f kk file r s' m' a0' -> pot_keep f (fst r) -> sz_ok f -> sz_ok (fst r).
Proof.
  intros s m s' m' file f kk r a0' GZ (RF & _ & STEP & _) PK SZ.
  exact (pot_keep_szA s m s' m' file f (fst r) GZ (gzf_afterA s m s' m' file f r a0' kk GZ RF STEP) PK SZ).
Qed.

End HandleA.

Section BudgetA.
Variable RT : rt_sig.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.

(** A call's fake-frame depth, credit and live room, at a case of a run with at most [1 + i] gz functions called so
    far ([i <= 1] operations done), from FUZZ_GZ's budgets at the entry state [Σ0]. *)
Lemma call_budgetsA : forall (Σ0 Σ : rts RT) (f : Z) (fs : list gz_fn) (i : nat) (fn : gz_fn),
  (i <= 1)%nat -> (length fs <= 1 + i)%nat ->
  rt_frames RT Σ = (f, 2%nat) :: rt_frames RT Σ0 ->
  rt_credit RT Σ0 - rt_credit RT Σ <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs) ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat ->
  (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX ->
  (length (rt_frames RT Σ) + fk_of fn <= FRAMES_MAX)%nat /\ cr_of fn <= rt_credit RT Σ
  /\ Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of fn) <= LIVE_MAX.
Proof.
  intros Σ0 Σ f fs i fn HI HL FRS CR LV B2 B3 B4.
  destruct CRED as (FK & CB).
  destruct (FK fn) as (FKn & CRn).
  split; [| split].
  - rewrite FRS. cbn [length]. unfold FUZZ_FK_GZ in *. lia.
  - assert (S : fold_right Z.add 0 (map cr_of fs) + cr_of fn <= FUZZ_CR_GZ - HARNESS_FRAME_CR).
    { destruct fs as [|g1 [|g2 [|g3 fs3]]]; cbn [map fold_right length] in *; try lia.
      - specialize (CB fn fn fn fn). destruct (FK fn) as (_ & C1). lia.
      - specialize (CB g1 fn fn fn). destruct (FK fn) as (_ & C1). destruct (FK g1) as (_ & C2). lia.
      - specialize (CB g1 g2 fn fn). destruct (FK fn) as (_ & C1). destruct (FK g1) as (_ & C2).
        destruct (FK g2) as (_ & C3). lia. }
    lia.
  - pose proof (LV24 fn). unfold live_used, FUZZ_LIVE_GZ in *. lia.
Qed.

(** [call_budgetsA]'s credit at the amortized tally: with the handle's potential [P] in the
    spent credit, [P] and the call's table entry fit the credit together (a refund-form call charges at most that). *)
Lemma call_budgetsAr : forall (Σ0 Σ : rts RT) (fs : list gz_fn) (i : nat) (fn : gz_fn) (P : Z),
  (i <= 1)%nat -> (length fs <= 1 + i)%nat ->
  rt_credit RT Σ0 - rt_credit RT Σ + P <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs) ->
  FUZZ_CR_GZ <= rt_credit RT Σ0 ->
  P + cr_of fn <= rt_credit RT Σ.
Proof.
  intros Σ0 Σ fs i fn P HI HL CR B3.
  destruct CRED as (FK & CB).
  assert (S : fold_right Z.add 0 (map cr_of fs) + cr_of fn <= FUZZ_CR_GZ - HARNESS_FRAME_CR).
  { destruct fs as [|g1 [|g2 [|g3 fs3]]]; cbn [map fold_right length] in *; try lia.
    - specialize (CB fn fn fn fn). destruct (FK fn) as (_ & C1). lia.
    - specialize (CB g1 fn fn fn). destruct (FK fn) as (_ & C1). destruct (FK g1) as (_ & C2). lia.
    - specialize (CB g1 g2 fn fn). destruct (FK fn) as (_ & C1). destruct (FK g1) as (_ & C2).
      destruct (FK g2) as (_ & C3). lia. }
  lia.
Qed.

(** The call's stack premise ([call_ok]) at the harness's sp ([sp1 - 96]), from the world's stack facts. *)
Lemma call_okA : forall (Σ0 Σ : rts RT) (m : mem) (lo usp sp1 : Z),
  stk bsegs m lo (sp1 - 96) -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> rt_sp0 RT Σ = rt_sp0 RT Σ0 ->
  (sp1 = usp - 256 \/ sp1 = usp - 272) -> sp1 mod 32 = 0 -> lo + FUZZ_STACK_GZ <= usp -> usp + 16 <= USTACK_TOP ->
  call_ok RT Σ m (wz (sp1 - 96)) lo.
Proof.
  intros Σ0 Σ m lo usp sp1 ST LOW SP0 S1 S2 S4 S5. pose proof ST as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  unfold call_ok. rewrite EUS, SP0. unfold RT_STACK, USTACK_TOP.
  split; [exact ST|]. split; [exact LOW|]. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia.
Qed.

End BudgetA.

(** The harness's cells across a change of memory that keeps every byte at or above its sp ([sp1 - 96]), its fake
    frame's first 248 bytes and the frame's 32 shadow bytes (a call's frame at the pushed client: frame_above,
    client_keep on the client's own frame, and the frame-shadow law).  On the both image the fake frame is of
    class 2, and the cells name the handle [file] (the frame's cell at sp1 + 72, above sp1 - 96: kept) and the
    flag [live8] of the cell at sp1 + 8; the change of memory keeps both, so they are the same after it. *)
Lemma hcells_afterA : forall (m m' : mem) (usp sp1 f file : Z) (live8 : bool) (rsav : list word),
  hcellsP m usp sp1 f file live8 rsav ->
  (forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x) ->
  (forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x) ->
  (forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x) ->
  (forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m' x = m x) ->
  0 <= f -> sp1 + 136 <= usp - 104 ->
  hcellsP m' usp sp1 f file live8 rsav.
Proof.
  intros m m' usp sp1 f file live8 rsav HC AB FK SH KE F0 SU.
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                  & (jw & H9w) & (je & H9) & (ve & H10)).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8)))))
            (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
            (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
            (ex_intro _ ve _)))))))))))).
  - apply (rw_cells_agree_nw bsegs m m' sp1 _ H1). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 128) _ HV). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 136) _ H2). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (usp - 104) _ H3). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' f _ H5). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 32) _ H6). intros x Hx. apply FK. cbn in Hx. lia.
  - rewrite FS in H7 |- *. apply (rw_cells_agree_nw bsegs m m' (shad f) _ H7). intros x Hx. apply SH.
    rewrite FS1. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 - 96) _ H8). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 64) _ H9w). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 128) _ H9). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' D_defs.ERRNO_A _ H10). intros x Hx. apply KE. cbn in Hx. lia.
Qed.

(** The input still to decode across a call: its bytes, which the call keeps (client memory), and its shadow, from
    ART at the new state and the client chunk it lies in, still live there. *)
Lemma input_afterA : forall (RT : rt_sig) (AF : art_facts RT) (Σ' : rts RT) (m m' : mem) (dp : Z) (rest : list Z) p n,
  bytes_at bsegs m dp (gz_bytes rest) ->
  (forall x : word, dp <= bv_unsigned x < dp + zlen rest -> m' x = m x) ->
  ART RT Σ' m' -> In (p, n) (rt_live RT Σ') -> p <= dp -> dp + zlen rest <= p + n ->
  bytes_at bsegs m' dp (gz_bytes rest) /\ (0 < zlen rest -> acc bsegs m' dp (zlen rest)).
Proof.
  intros RT AF Σ' m m' dp rest p n BY KP HA IN P1 P2. split.
  - apply (bytes_at_agree bsegs m m' dp _ BY). intros x Hx. apply KP. unfold gz_bytes, zlen in *.
    rewrite length_map in Hx. lia.
  - intros Z1. destruct (af_acc_live RT AF Σ' m' p n HA IN) as [_ ACC].
    apply (acc_sub bsegs m' p n dp (zlen rest) ACC); lia.
Qed.

Lemma fold_add_acc : forall (l : list Z) a, fold_right Z.add a l = a + fold_right Z.add 0 l.
Proof. induction l as [|x l IH]; intros a; cbn [fold_right]; [lia|]. rewrite IH. lia. Qed.

(** The both image's fake frame is of class 2. *)
Lemma fs_size_2 : fs_size 2 = 256.
Proof. reflexivity. Qed.

Section KitW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option G -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
(** The client's own memory, any part of it (plain GzH/HarnessPro's [L_csub]). *)
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
(** A live handle's potential is nonnegative (the instance's [gz_Phi]: [gzf] reads [avail_in] from an unsigned field,
    and a seek's skip is nonnegative). *)
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G), gzf s m file r -> api_ok r -> 0 <= hpot r.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** A call's premises at a case's world: its env at the pushed client, the handle, the stack bound and alignment,
    ART and [call_ok], and the fake-frame / credit / live room (plain HarnessKit's [hw_call_pre]). *)
Lemma hw_call_preA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (fn : gz_fn),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  envA Σ (cl_push c (f, 2%nat)) s m (owned r) (wz (sp1 - 96)) tp lo
  /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ lo <= bv_unsigned (wz (sp1 - 96)) - stack_of fn /\ bv_unsigned (wz (sp1 - 96)) mod 16 = 0
  /\ ART RT Σ m /\ call_ok RT Σ m (wz (sp1 - 96)) lo
  /\ (length (rt_frames RT Σ) + fk_of fn <= FRAMES_MAX)%nat /\ cr_of fn <= rt_credit RT Σ
  /\ Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of fn) <= LIVE_MAX.
Proof using CRED LV24 STKB HPOT0.
  intros until fn. intros HI HW.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC).
  pose proof (HPOT0 s m file r GZF API) as P0.
  pose proof (call_budgetsA RT fk_of cr_of lv_of CRED LV24 Σ0 Σ f fs i fn HI LEN FRS ltac:(lia) LV B2 B3 B4)
    as (BF & BC & BL).
  pose proof (call_okA RT Σ0 Σ m lo usp sp1 STK LOW SP0 S1 S2 S4 S5) as COK.
  pose proof STK as (LO0 & _ & _).
  destruct (STKB fn) as (SK0 & SK1).
  unfold FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  refine (conj EN (conj GZF (conj MOK (conj API (conj _ (conj _ (conj AR (conj COK (conj BF (conj BC BL)))))))))).
  - rewrite EUS. lia.
  - rewrite EUS. Z.div_mod_to_equations. lia.
Qed.

(** A refund-form call's credit premise at a case's world: the handle's potential and the call's table
    entry fit the credit together, so a charge of at most [hpot r + cr_of fn] fits. *)
Lemma hw_call_preAr : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (fn : gz_fn),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  hpot r + cr_of fn <= rt_credit RT Σ.
Proof using CRED.
  intros until fn. intros HI HW.
  destruct HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW16).
  destruct HW16 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN & CR & _ & _ & _ & B3 & _).
  exact (call_budgetsAr RT fk_of cr_of CRED Σ0 Σ fs i fn (hpot r) HI LEN CR B3).
Qed.

(** The ceiling under the mode cell's VLA: its shadow [vsh] (12 bytes, 96 bytes of stack) and the zero bytes from
    the entry's ceiling down to [sp1] sit on the entry's [rt_vsh], so [rt_ceil] is at least [sp1 - 96]. *)
Lemma ceil_vlaA : forall (Σ0 Σ : rts RT) (vsh : list byte) (sp1 : Z),
  rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 -> vsh_okP vsh ->
  sp1 <= rt_ceil RT Σ0 -> sp1 - 96 <= rt_ceil RT Σ.
Proof.
  intros Σ0 Σ vsh sp1 E (L & _) C. set (C0 := rt_ceil RT Σ0) in *.
  assert (D0 : 0 <= (C0 - sp1) / 8) by (apply Z.div_pos; lia).
  pose proof (Z.mul_div_le (C0 - sp1) 8 ltac:(lia)) as D1.
  assert (EC0 : C0 = 2 ^ 47 - 8 * Z.of_nat (length (rt_vsh RT Σ0))) by reflexivity.
  unfold rt_ceil. rewrite E, !length_app, L. unfold zrun. rewrite repeat_length.
  rewrite !Nat2Z.inj_add, Z2Nat.id by exact D0. lia.
Qed.

(** A call's ceiling premise (kit (e2): [bv_unsigned sp <= rt_ceil RT Σ]) at the harness's sp [sp1 - 96]. *)
Lemma hw_ceilA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  bv_unsigned (wz (sp1 - 96)) <= rt_ceil RT Σ.
Proof using.
  intros until rest. intros HW.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & _).
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  rewrite EUS. exact (ceil_vlaA Σ0 Σ vsh sp1 VSH LVS ltac:(lia)).
Qed.

Lemma hw_szA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> sz_ok r.
Proof using.
  intros until rest. intros HW. repeat (destruct HW as [_ HW]). exact HW.
Qed.

(** The world after a call that writes no client memory ([X = []]), at one more operation done, from the call's
    post: its env at the pushed client, its frame, [rt_after_f], the runtime counters and the handle after
    (plain HarnessKit's [hw_call]); the operation's input bytes [pre] are consumed.  The credit premise is the
    amortized one: the call spends at most the entry handle's potential and its table entry, and leaves
    the result's potential ([hw_afterA]: a constant-form call whose result's potential is no larger). *)
Lemma hw_afterAr : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (fn : gz_fn) (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G),
  (i <= 1)%nat ->
  (* the both image: the world's input is not empty at a case (the operation byte), so the frame's cell at
     sp1 + 8 holds ~(f + 64) before the call ([hcellsP]'s flag), and it does after it *)
  0 < zlen (pre ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) [] ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of fn)%nat ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file (dp + zlen pre) rest.
Proof using AF LAWS CLAWS PUSH L_csub LV24.
  intros until r'. intros HI ZPR HW EN' FRM' RAF FRS' CR' SP0' VS' LV' GZF' MOK' API' SZ'.
  assert (EF0 : (0 <? zlen (pre ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true)
    by (apply Bool.orb_true_iff; right; apply Z.ltb_lt; lia).
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & _).
  pose proof PUSH as (P1 & P2 & _ & _ & P5 & _ & P7 & P8 & P9).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  (* the frame since the entry, at c *)
  pose proof (P5 c (f, 2%nat) s s' m m' (wz (sp1 - 96)) [] FRM') as FRc.
  assert (FRu : frame c s s' m m' (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m m' (wz usp) (wz (sp1 - 96)) [] ERRNO_IV); [exact FRc | rewrite EUS, EUU; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m' (wz usp) ERRNO_IV FR FRu) as FR'.
  (* what the call keeps: above sp, the pushed frame and its shadow, the input *)
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (AB : forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x).
  { intros x Hx. apply (L_above _ s s' m m' (wz (sp1 - 96)) [] x FRM'); [rewrite EUS; lia | exact I]. }
  assert (FK : forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) [] f 2%nat x FRM' INF ltac:(lia));
      [left; rewrite fs_size_2; lia | exact I]. }
  assert (SH : forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) [] f 2%nat x FRM' INF ltac:(lia));
      [right; rewrite fs_size_2; lia | exact I]. }
  assert (KE : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m' x = m x).
  { intros x Hx. exact (L_ckeep _ s s' m m' (wz (sp1 - 96)) [] D_defs.ERRNO_A 4 x FRM' (P9 (cl_push c (f, 2%nat)) s _) Hx I). }
  rewrite EF0 in HC.
  assert (HC' : hcellsP m' usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav)
    by (rewrite EF1; apply (hcells_afterA m m'); try assumption; lia).
  (* the input left *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m' x = m x).
  { intros x Hx. apply (L_ckeep _ s s' m m' (wz (sp1 - 96)) [] (dp + zlen pre) (zlen rest) x FRM' CLs); [lia | exact I]. }
  pose proof (L_cfr _ s s' m m' (wz (sp1 - 96)) [] (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & P1' & P2'). exists p, n. split; [exact IN | lia]. }
  assert (DA' : bytes_at bsegs m' (dp + zlen pre) (gz_bytes rest) /\ (0 < zlen rest -> acc bsegs m' (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN' as (_ & _ & _ & ICL & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m' (dp + zlen pre) rest p n DATA KP AR' IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m' (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  refine (conj E0 (conj A0 (conj FR' (conj EN' (conj GZF' (conj MOK' (conj API' (conj HC'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR' (conj MI' (conj STK' (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ (conj LVS (conj C0 SZ'))))))))))))))))))))
    ))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite FRS', FRS. reflexivity.
  - rewrite SP0', SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right]. rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

(** [hw_afterAr] for a call charged its table entry with no refund ([gz_contract_A]), whose result's potential is no
    larger than the entry handle's. *)
Lemma hw_afterA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (fn : gz_fn) (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G),
  (i <= 1)%nat ->
  0 < zlen (pre ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) [] ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - cr_of fn <= rt_credit RT Σ' -> hpot r' <= hpot r ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of fn)%nat ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file (dp + zlen pre) rest.
Proof using AF LAWS CLAWS PUSH L_csub LV24.
  intros until r'. intros HI ZPR HW EN' FRM' RAF FRS' CR' HP' SP0' VS' LV' GZF' MOK' API' SZ'.
  exact (hw_afterAr i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest fn s' m' Σ' r' HI ZPR HW EN'
           FRM' RAF FRS' ltac:(lia) SP0' VS' LV' GZF' MOK' API' SZ').
Qed.

(** The join, from the world after the call: at_joinA's continuing branch. *)
Lemma join_afterA : forall (k : nat) (fs' : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (file dp' : Z) (rest' : list Z) (r' : option G)
    (s' : St) (m' : mem) (Σ' : rts RT) (cf' : config)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworldA (2 - k) fs' c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file dp' rest' -> frm0 fc -> hroomP k r' ->
  (* the both image's registers at the join: s2 the fake frame's shadow, s3 the input left, s4 the counter, s7
     the jump table, s8 the next byte; the handle is in the frame (hworldA's cells) *)
  ASTA RT Σ' (fun _ => True)
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (zlen rest')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz dp') s9v
                 s10v s11v t3 t4 t5 t6)
            F (wz loopP_join) fc None m' (seg_rom bsegs))) cf' ->
  at_joinA k fs' c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh dp' rest' (r', false) s' cf'.
Proof.
  intros until fc. intros HW FRM ROOM HA. unfold HarnessDefsP.at_joinA.
  exists file, Σ', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (wz (zlen rest')), (wz (Z.of_nat k)), s5v, s6v,
    (wz JT_P), (wz dp'), s9v, s10v, s11v, t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd]. split; [exact HW|]. split; [exact FRM|]. split; [exact ROOM|]. exact HA.
Qed.

(** The exit with -1 in s10 (the both image's result register), from the world after the call: at_joinA's
    stopping branch. *)
Lemma join_stopA : forall (k : nat) (fs' : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (file dp' : Z) (rest' : list Z) (r' : option G)
    (s' : St) (m' : mem) (Σ' : rts RT) (cf' : config)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s9v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworldA (2 - k) fs' c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file dp' rest' -> frm0 fc -> hroomP k r' ->
  ASTA RT Σ' (fun _ => True)
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v s9v (wz (-1)) s11v t3 t4 t5 t6)
            F (wz loopP_exit) fc None m' (seg_rom bsegs))) cf' ->
  at_joinA k fs' c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh dp' rest' (r', true) s' cf'.
Proof.
  intros until fc. intros HW FRM ROOM HA. unfold HarnessDefsP.at_joinA.
  exists file, Σ', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s3v, s4v, s5v, s6v, s7v, s8v, s9v, (wz 0), s11v,
    t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd]. split; [exact HW|]. split; [exact FRM|]. split; [exact ROOM|]. exact HA.
Qed.

End KitW.

Section CallJoin.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G), gzf s m file r -> api_ok r -> 0 <= hpot r.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gz_contract_A :=
  (GzContractsB.gz_contract_A pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of cr_of
     lv_of).

(** A case of one call after which the harness goes to the join or, by the model's [stop x], to the exit
    ([bltz a0, 0x8722c], where s9 := -1; shape 2, case 4), from the case's start config [ms0].
    - The walk to the callee's entry keeps the memory, F and fc; at the entry ra is the return address [RA], a0
      the handle, the harness registers as at the join with [pin] consumed, and the callee's [pre] and buffers
      hold (the other registers are free).
    - The callee's [gz_contract_A] at [cl_push c (f, 1)], with no caller buffer write; [R] gives the handle after,
      its step by at most [kk] and api_ok ([res_api_afterA], [res_same_afterA]).
    - The walk from the return (any a/t registers, F, fc and memory, with the call's [R]) keeps every register and
      ends at the join, or at the exit with s9 = -1 when [stop x]. *)
Lemma call_branchA : forall {A : Type} (fn : gz_fn) (act : @M St A) (kont : A -> @M St (option G * bool))
    (hd : A -> option G) (stop : A -> bool)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z)) (R : A -> St -> mem -> word -> Prop) (kk : Z)
    (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z)
    (pin rest : list Z) (RA : Z) (s5v s6v s9v s10v s11v : word) (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop)
    (ms0 : machine_state) (cf : config),
  (k <= 1)%nat ->
  0 < zlen (pin ++ rest) -> hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  frm0 fc -> croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  gz_contract_A fn r act [] hd pre Bs R ->
  (gzf s m file r -> api_ok r -> forall x s' m' a0',
     R x s' m' a0' -> gzf s' m' file (hd x) /\ gz_step r (hd x) kk /\ api_ok (hd x)) ->
  (forall x s' m' a0', R x s' m' a0' -> hpot (hd x) <= hpot r) ->
  (forall x s' m' a0', R x s' m' a0' -> sz_ok r -> sz_ok (hd x)) ->
  0 <= kk <= 2 ^ 32 ->
  (forall x, kont x = mret (hd x, stop x)) ->
  evt bsegs (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word,
      ms = MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                   s9v s10v s11v t3 t4 t5 t6)
              F (wz (pc_of fn)) fc None m (seg_rom bsegs)
      /\ pre (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)) (wz file) a1 a2 a3 a4 a5 a6 a7
      /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
           (Bs (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)))) ms0 ->
  ret_pc (wz RA) = wz RA ->
  (forall (x : A) (s' : St) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
          (m' : mem),
     R x s' m' a0 ->
     evt bsegs
       (eq (if stop x
            then MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v (wz (-1)) s11v t3 t4 t5 t6)
                    F' (wz loopP_exit) fc' None m' (seg_rom bsegs)
            else MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v s10v s11v t3 t4 t5 t6)
                    F' (wz loopP_join) fc' None m' (seg_rom bsegs)))
       (MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                s9v s10v s11v t3 t4 t5 t6)
           F' (wz RA) fc' None m' (seg_rom bsegs))) ->
  implMA bsegs node nstep obsF (mbind act kont) s
    (at_joinA k (fs ++ [fn]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pin) rest) cf.
Proof using AF Hnobs LAWS CLAWS PUSH L_csub CRED LV24 STKB HPOT0.
  intros A fn act kont hd stop pre Bs R kk k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp pin rest
    RA s5v s6v s9v s10v s11v F fc PMc ms0 cf HK ZPR HW FRM ROOM FDO MST HA CON RK RP RSZ KB KEQ WALK RAE RWALK.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh s m Σ r file dp (pin ++ rest) fn ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push
                RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as SZ0.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA)
    | intros ms <-; exact WALK |].
  intros c0 Hc0.
  destruct (ASTA_unpack RT Σ _ _ c0 Hc0) as (ms1 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                                 & -> & PRE & BUF) & Hc1).
  clear Hc0.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact CON.
  - exact EN.
  - exact PRE.
  - exact BUF.
  - exact SKB.
  - exact AL.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact AR.
  - exact COK.
  - eapply hw_ceilA. exact HW.
  - exact BF.
  - exact BC.
  - exact BL.
  - unfold entry_st. exact Hc1.
  - intros x s' cf' POST.
    destruct POST as (Σ' & HA' & FRS' & CR' & SP0' & VS' & LV' & LK).
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (GP & RAF) & HA'').
    destruct GP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES').
    cbn [ms_mem] in RAF.
    destruct (RK GZF API x s' m' a0' RES') as (GZF' & STEP & API').
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk
                  GZF GZF' STEP MOK) as MOK'.
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk k
                  GZF GZF' STEP KB ROOM) as HR'.
    pose proof (hw_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                  cl_push RT AF cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1
                  f vsh s m Σ r file dp pin rest fn s' m' Σ' (hd x) ltac:(lia) ZPR HW EN' FRAME' RAF FRS' CR'
                  (RP x s' m' a0' RES') SP0' VS' LV' GZF' MOK' API'
                  (RSZ x s' m' a0' RES' SZ0)) as HW'.
    replace (S (1 - k)) with (2 - k)%nat in HW' by lia.
    rewrite RAE in HA''.
    rewrite KEQ.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf')); [exact mat_stable_true
      | exact (asta_pin RT Σ' _ _ cf' HA'') | intros ms <-; exact (RWALK x s' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RES')
      |].
    intros c2 Hc2. pose proof (asta_true RT Σ' _ _ c2 Hc2) as Hc3. clear Hc2.
    revert Hc3. destruct (stop x); intros Hc3.
    + eapply join_stopA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
    + eapply join_afterA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
Qed.

(** A case of one call whose result the harness drops (shape 1): [call_branchA] that never stops. *)

Local Notation gz_contract_Acr :=
  (GzContractsB.gz_contract_Acr pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of lv_of).

(** [call_branchA] for a refund-form callee ([gz_contract_Acr]: charge [cr], refund [rf x]): the charge
    is at most the entry handle's potential and the call's table entry, and the refund covers the result's
    potential (the write side's statements give back [gz_Phi] of their result). *)
Lemma call_branchAr : forall {A : Type} (fn : gz_fn) (cr : Z) (rf : A -> Z) (act : @M St A)
    (kont : A -> @M St (option G * bool)) (hd : A -> option G) (stop : A -> bool)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z)) (R : A -> St -> mem -> word -> Prop) (kk : Z)
    (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z)
    (pin rest : list Z) (RA : Z) (s5v s6v s9v s10v s11v : word) (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop)
    (ms0 : machine_state) (cf : config),
  (k <= 1)%nat ->
  0 < zlen (pin ++ rest) -> hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  frm0 fc -> croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  gz_contract_Acr fn cr rf r act [] hd pre Bs R ->
  cr <= hpot r + cr_of fn ->
  (gzf s m file r -> api_ok r -> forall x s' m' a0',
     R x s' m' a0' -> gzf s' m' file (hd x) /\ gz_step r (hd x) kk /\ api_ok (hd x)) ->
  (forall x s' m' a0', R x s' m' a0' -> hpot (hd x) <= rf x) ->
  (forall x s' m' a0', R x s' m' a0' -> sz_ok r -> sz_ok (hd x)) ->
  0 <= kk <= 2 ^ 32 ->
  (forall x, kont x = mret (hd x, stop x)) ->
  evt bsegs (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word,
      ms = MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                   s9v s10v s11v t3 t4 t5 t6)
              F (wz (pc_of fn)) fc None m (seg_rom bsegs)
      /\ pre (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)) (wz file) a1 a2 a3 a4 a5 a6 a7
      /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
           (Bs (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)))) ms0 ->
  ret_pc (wz RA) = wz RA ->
  (forall (x : A) (s' : St) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
          (m' : mem),
     R x s' m' a0 ->
     evt bsegs
       (eq (if stop x
            then MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v (wz (-1)) s11v t3 t4 t5 t6)
                    F' (wz loopP_exit) fc' None m' (seg_rom bsegs)
            else MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v s10v s11v t3 t4 t5 t6)
                    F' (wz loopP_join) fc' None m' (seg_rom bsegs)))
       (MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                s9v s10v s11v t3 t4 t5 t6)
           F' (wz RA) fc' None m' (seg_rom bsegs))) ->
  implMA bsegs node nstep obsF (mbind act kont) s
    (at_joinA k (fs ++ [fn]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pin) rest) cf.
Proof using AF Hnobs LAWS CLAWS PUSH L_csub CRED LV24 STKB HPOT0.
  intros A fn cr rf act kont hd stop pre Bs R kk k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp pin rest
    RA s5v s6v s9v s10v s11v F fc PMc ms0 cf HK ZPR HW FRM ROOM FDO MST HA CON BX RK RP RSZ KB KEQ WALK RAE RWALK.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh s m Σ r file dp (pin ++ rest) fn ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & _ & BL).
  pose proof (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push
                RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as SZ0.
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (pin ++ rest) fn ltac:(lia) HW) as BC.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA)
    | intros ms <-; exact WALK |].
  intros c0 Hc0.
  destruct (ASTA_unpack RT Σ _ _ c0 Hc0) as (ms1 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                                 & -> & PRE & BUF) & Hc1).
  clear Hc0.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact CON.
  - exact EN.
  - exact PRE.
  - exact BUF.
  - exact SKB.
  - exact AL.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact AR.
  - exact COK.
  - eapply hw_ceilA. exact HW.
  - exact BF.
  - lia.
  - exact BL.
  - unfold entry_st. exact Hc1.
  - intros x s' cf' POST.
    destruct POST as (Σ' & HA' & FRS' & CR' & SP0' & VS' & LV' & LK).
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (GP & RAF) & HA'').
    destruct GP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES').
    cbn [ms_mem] in RAF.
    destruct (RK GZF API x s' m' a0' RES') as (GZF' & STEP & API').
    pose proof (RP x s' m' a0' RES') as RP'.
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk
                  GZF GZF' STEP MOK) as MOK'.
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk k
                  GZF GZF' STEP KB ROOM) as HR'.
    pose proof (hw_afterAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                  cl_push RT AF cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1
                  f vsh s m Σ r file dp pin rest fn s' m' Σ' (hd x) ltac:(lia) ZPR HW EN' FRAME' RAF FRS' ltac:(lia) SP0'
                  VS' LV' GZF' MOK' API' (RSZ x s' m' a0' RES' SZ0)) as HW'.
    replace (S (1 - k)) with (2 - k)%nat in HW' by lia.
    rewrite RAE in HA''.
    rewrite KEQ.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf')); [exact mat_stable_true
      | exact (asta_pin RT Σ' _ _ cf' HA'') | intros ms <-; exact (RWALK x s' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RES')
      |].
    intros c2 Hc2. pose proof (asta_true RT Σ' _ _ c2 Hc2) as Hc3. clear Hc2.
    revert Hc3. destruct (stop x); intros Hc3.
    + eapply join_stopA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
    + eapply join_afterA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
Qed.

(** [call_joinA] for a refund-form callee: [call_branchAr] that never stops (case 10's gzflush). *)
Lemma call_joinAr : forall {A : Type} (fn : gz_fn) (cr : Z) (rf : A -> Z) (act : @M St A)
    (kont : A -> @M St (option G * bool)) (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z)) (R : A -> St -> mem -> word -> Prop) (kk : Z)
    (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z)
    (pin rest : list Z) (RA : Z) (s5v s6v s9v s10v s11v : word) (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop)
    (ms0 : machine_state) (cf : config),
  (k <= 1)%nat ->
  0 < zlen (pin ++ rest) -> hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  frm0 fc -> croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  gz_contract_Acr fn cr rf r act [] hd pre Bs R ->
  cr <= hpot r + cr_of fn ->
  (gzf s m file r -> api_ok r -> forall x s' m' a0',
     R x s' m' a0' -> gzf s' m' file (hd x) /\ gz_step r (hd x) kk /\ api_ok (hd x)) ->
  (forall x s' m' a0', R x s' m' a0' -> hpot (hd x) <= rf x) ->
  (forall x s' m' a0', R x s' m' a0' -> sz_ok r -> sz_ok (hd x)) ->
  0 <= kk <= 2 ^ 32 ->
  (forall x, kont x = mret (hd x, false)) ->
  evt bsegs (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word,
      ms = MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                   s9v s10v s11v t3 t4 t5 t6)
              F (wz (pc_of fn)) fc None m (seg_rom bsegs)
      /\ pre (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)) (wz file) a1 a2 a3 a4 a5 a6 a7
      /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
           (Bs (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)))) ms0 ->
  ret_pc (wz RA) = wz RA ->
  (forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
     evt bsegs
       (eq (MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                    s9v s10v s11v t3 t4 t5 t6)
               F' (wz loopP_join) fc' None m' (seg_rom bsegs)))
       (MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                s9v s10v s11v t3 t4 t5 t6)
           F' (wz RA) fc' None m' (seg_rom bsegs))) ->
  implMA bsegs node nstep obsF (mbind act kont) s
    (at_joinA k (fs ++ [fn]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pin) rest) cf.
Proof using AF Hnobs LAWS CLAWS PUSH L_csub CRED LV24 STKB HPOT0.
  intros A fn cr rf act kont hd pre Bs R kk k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp pin rest RA
    s5v s6v s9v s10v s11v F fc PMc ms0 cf HK ZPR HW FRM ROOM FDO MST HA CON BX RK RP RSZ KB KEQ WALK RAE RWALK.
  apply (call_branchAr fn cr rf act kont hd (fun _ => false) pre Bs R kk k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s
           m Σ r file dp pin rest RA s5v s6v s9v s10v s11v F fc PMc ms0 cf HK ZPR HW FRM ROOM FDO MST HA CON BX RK RP RSZ KB KEQ WALK RAE).
  intros x s' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' _. apply RWALK.
Qed.

End CallJoin.
