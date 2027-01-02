(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_KCount2 — the kernel map count above FLOOR2 is at most the ledger's (pc-inflate,           ;   
             s1). NEW. A port of the collaborators' Spec/LB_KCount (git            ) to the live KL and event_post.

    [LN2 L mo]: (i) kcnt (the kernel maps ending above FLOOR2) <= lcnt L (the ledger groups and metas ending above
    FLOOR2); (ii) LIM2 <= vm_limit, the commit room Unforced2 uses; (iii) the brk region starts at start_brk, so the
    brk maps stay below FLOOR2. Every ledger event keeps LN2: [ln2_brk0], [ln2_brk_grow], [ln2_mmap_rw],
    [ln2_mmap_none], [ln2_mmap_fixed], [ln2_munmap], [ln2_mprotect]. The kernel effect of each event is the one the
    live LB_Kernel li_* lemmas read. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.KStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Relim Core.Spec.Unforced
  Core.Spec.LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling. Context {CE__ : Ceiling}.

Definition gabove (g : Z * Z) : bool := FLOOR2 <? fst g + mmap_len (snd g).
Definition mabove (m : Z * Z * Z) : bool := FLOOR2 <? fst (fst m) + mmap_len (snd (fst m)).
Definition lcnt (L : mled) : Z :=
  Z.of_nat (length (List.filter gabove (ld_groups L))) + Z.of_nat (length (List.filter mabove (ld_metas L))).

Definition LN2 (L : mled) (mo : Model) : Prop :=
  kcnt (vm_maps (m_vmmaps mo)) <= lcnt L
  /\ LIM2 <= vm_limit (m_vmmaps mo)
  /\ (forall b l, ld_brkreg L = Some (b, l) -> b = bv_unsigned (vm_start_brk (m_vmmaps mo))).

Lemma kcnt_cons e l : kcnt (e :: l) = (if live_at FLOOR2 e then 1 else 0) + kcnt l.
Proof. unfold kcnt. cbn [List.filter]. destruct (live_at FLOOR2 e); cbn [length]; lia. Qed.

Lemma lcnt_nonneg L : 0 <= lcnt L.
Proof. unfold lcnt. lia. Qed.

Lemma lcnt_add_group a len L :
  lcnt (set_groups ((a, len) :: ld_groups L) L) = (if gabove (a, len) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (gabove (a, len)); cbn [length]; lia. Qed.
Lemma lcnt_add_meta a len L :
  lcnt (set_metas ((a, len, 0) :: ld_metas L) L) = (if mabove (a, len, 0) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (mabove (a, len, 0)); cbn [length]; lia. Qed.

Lemma lcnt_bump a L : lcnt (set_metas (map (bump_meta a) (ld_metas L)) L) = lcnt L.
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_metas]. f_equal. f_equal.
  induction (ld_metas L) as [|[[b l] k] ms IH]; [reflexivity|]. cbn [map List.filter].
  assert (E : mabove (bump_meta a (b, l, k)) = mabove (b, l, k)).
  { unfold bump_meta. destruct (b + (1 + k) * PGSZ =? a); reflexivity. }
  rewrite E. destruct (mabove (b, l, k)); cbn [length]; rewrite IH; reflexivity.
Qed.

Lemma lcnt_brk_post L req z : lcnt (event_post L (EBrk req) z) = lcnt L.
Proof.
  unfold event_post. destruct (req =? 0); [reflexivity|]. destruct (z =? req); [|reflexivity].
  destruct (ld_brk L); try reflexivity; destruct (ld_brkreg L) as [[b l]|]; reflexivity.
Qed.

Lemma brkreg_brk_post L req z b l : ld_brkreg (event_post L (EBrk req) z) = Some (b, l) ->
  exists l0, ld_brkreg L = Some (b, l0).
Proof.
  unfold event_post.
  destruct (req =? 0); [cbn; intros E; exists l; exact E|].
  destruct (z =? req); [|cbn; intros E; exists l; exact E].
  destruct (ld_brk L).
  all: try (cbn; intros E; exists l; exact E).
  all: destruct (ld_brkreg L) as [[b0 l0]|] eqn:ER; cbn; intros E;
       first [ injection E as <- <-; exists l0; reflexivity | rewrite ER in E; discriminate | exists l; exact E ].
Qed.

Lemma lcnt_remove_group L a l0 : List.NoDup (map fst (ld_groups L)) -> In (a, l0) (ld_groups L) ->
  lcnt (set_groups (g_remove a (ld_groups L)) L) = lcnt L - (if gabove (a, l0) then 1 else 0).
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_groups]. intros ND Hin.
  enough (E : Z.of_nat (length (List.filter gabove (g_remove a (ld_groups L)))) =
             Z.of_nat (length (List.filter gabove (ld_groups L))) - (if gabove (a, l0) then 1 else 0)) by lia.
  revert ND Hin. generalize (ld_groups L). intros gs ND Hin.
  induction gs as [|[b n] gs IH]; [destruct Hin|]. cbn in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [g_remove fst]. destruct (Z.eqb_spec b a) as [->|NE].
  - destruct Hin as [E|Hin].
    + injection E as ->. cbn. destruct (gabove (a, l0)); cbn [length]; lia.
    + exfalso. apply NI. apply in_map_iff. exists (a, l0). auto.
  - destruct Hin as [E|Hin]; [injection E; intros; subst; congruence|].
    cbn. specialize (IH ND' Hin). destruct (gabove (b, n)); cbn [length]; lia.
Qed.

Lemma kcnt_map_remove maps aw nw : In (aw, nw) maps ->
  kcnt (map_remove maps aw) <= kcnt maps - (if live_at FLOOR2 (aw, nw) then 1 else 0).
Proof.
  intros Hin. unfold map_remove. induction maps as [|e l IH]; [destruct Hin|].
  cbn [List.filter]. destruct Hin as [->|Hin].
  - cbn [fst]. rewrite bv_eqb_refl. cbn [negb]. rewrite kcnt_cons.
    assert (kcnt (List.filter (fun p : word * word => negb (bv_eqb (fst p) aw)) l) <= kcnt l);
      [|destruct (live_at FLOOR2 (aw, nw)); lia].
    clear IH. induction l as [|e' l' IH']; cbn [List.filter]; [unfold kcnt; cbn; lia|].
    destruct (negb _); rewrite ?kcnt_cons; destruct (live_at FLOOR2 e'); lia.
  - specialize (IH Hin). destruct (negb (bv_eqb (fst e) aw)); rewrite ?kcnt_cons; destruct (live_at FLOOR2 e); lia.
Qed.

Lemma live_at_went a len : 0 <= a -> 0 < len -> a + mmap_len len < 2^64 ->
  live_at FLOOR2 (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) = gabove (a, len).
Proof.
  intros Ha Hl Hc. pose proof (mmap_len_ge len Hl).
  unfold live_at, gabove. cbn [fst snd]. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Lemma LN2_frame L L' mo mo' :
  LN2 L mo ->
  vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo) -> vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) ->
  vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo) ->
  lcnt L' = lcnt L -> ld_brkreg L' = ld_brkreg L ->
  LN2 L' mo'.
Proof.
  intros (C & S & B) E1 E2 E3 E5 E6. split; [|split].
  - rewrite E1, E5. exact C.
  - rewrite E2. exact S.
  - intros b l H. rewrite E6 in H. rewrite E3. exact (B b l H).
Qed.

(** ** The events *)

Lemma ln2_brk0 L pbrk mo rsp mo' evs z : KL L pbrk mo -> LN2 L mo -> ld_brk L = BPUntried ->
  nstep (NBrk 0) mo rsp mo' evs -> LN2 (set_brkph (BPQueried z) L) mo'.
Proof.
  intros HK HL Hph Hst. destruct (nstep_brk_inv 0 mo rsp mo' evs Hst) as (r & Hok & -> & _ & _).
  apply brk_r_ok_query in Hok. subst r. destruct (brk_model_next_query (m_vmmaps mo)) as (_ & E2 & _).
  apply (LN2_frame L _ mo); [exact HL| rewrite m_vmmaps_with_brk_next; exact E2
                             | rewrite m_vmmaps_with_brk_next; reflexivity| rewrite m_vmmaps_with_brk_next; reflexivity
                             | reflexivity| reflexivity].
Qed.

Lemma ln2_brk_grow L pbrk mo rsp mo' evs req a :
  KL L pbrk mo -> LN2 L mo -> GK (m_vmmaps mo) -> BB L + PGSZ <= 2^34 ->
  ((exists cur, ld_brk L = BPQueried cur /\ req = round_up_pg cur + 2 * PGSZ)
   \/ (exists b l, ld_brk L = BPLive /\ ld_brkreg L = Some (b, l) /\ req = b + l + PGSZ)) ->
  nstep (NBrk req) mo rsp mo' evs -> dec_brk pbrk req rsp = Some a ->
  LN2 (event_post L (EBrk req) (match a with BrkGrown => req | BrkSame => pbrk end)) mo'.
Proof.
  intros HK HL (G1 & G2 & G3) HBB Hpre Hst Hd. pose proof alloc_ceiling_lt as Hcl.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). pose proof (kl_phase _ _ _ HK) as P.
  pose proof HL as (C & HLIM & HBR).
  set (h := m_vmmaps mo) in *.
  assert (PH : bv_unsigned (vm_brk h) = pbrk /\ 0 < pbrk /\ pbrk < req /\ req <= 2^33 + 2^34 + 2 * PGSZ /\ req <> 0).
  { destruct Hpre as [(cur & Hph & ->)|(b & l & Hph & Hreg & ->)]; rewrite Hph in P.
    - destruct P as (Ecur & Ebrk & Epbrk & Hreg).
      rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2). unfold PGSZ in *.
      repeat split; lia.
    - destruct P as (b' & l' & Hreg' & Ebrk & Epbrk). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & R4 & R5 & _).
      pose proof (HBR b l Hreg) as Eb. fold h in Eb.
      unfold BB in HBB. rewrite Hph, Hreg in HBB.
      unfold PGSZ in *. repeat split; lia. }
  destruct PH as (Ebrk & Hp0 & Hreq & Hreq2 & NZ).
  destruct (nstep_brk_inv req mo rsp mo' evs Hst) as (r & Hok & Emo' & Ersp & _). fold h in Hok, Emo', Ersp.
  pose proof (dec_brk_Some _ _ _ _ Hd) as SH.
  assert (BRpost : forall z b l, ld_brkreg (event_post L (EBrk req) z) = Some (b, l) ->
                     b = bv_unsigned (vm_start_brk h)).
  { intros z b l E. destruct (brkreg_brk_post L req z b l E) as [l0 E0]. exact (HBR b l0 E0). }
  destruct a.
  - destruct SH as [SH _].
    rewrite Ersp in SH. assert (Er : r = Z_to_bv 64 req) by (inversion SH; reflexivity). subst r.
    assert (ALB : bv_unsigned (vm_brk h) mod 4096 = 0 /\ req mod 4096 = 0).
    { destruct Hpre as [(cur & Hph & ->)|(b & l & Hph & Hreg & ->)]; rewrite Hph in P.
      - destruct P as (Ecur & Ebrk' & _). rewrite Ebrk'.
        rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2).
        split; [rewrite Ecur; unfold PGSZ in S2; exact S2| apply mod4k_add; [rewrite Ecur; unfold PGSZ in S2; exact S2| unfold PGSZ; reflexivity]].
      - destruct P as (b' & l' & Hreg' & Ebrk' & _). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
        pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & R4 & _).
        unfold PGSZ in R2, R4. rewrite Ebrk'.
        split; [apply mod4k_add; assumption| apply mod4k_add; [apply mod4k_add; assumption| unfold PGSZ; reflexivity]]. }
    destruct (brk_model_next_grown_al h req ltac:(lia) ltac:(unfold PGSZ in *; lia) (proj1 ALB) (proj2 ALB)) as (_ & Emaps & _).
    split; [|split].
    + rewrite Emo', m_vmmaps_with_brk_next, Emaps, kcnt_cons, lcnt_brk_post.
      replace (live_at FLOOR2 (vm_brk h, Z_to_bv 64 (req - bv_unsigned (vm_brk h)))) with false.
      * fold h in C. lia.
      * symmetry. unfold live_at. cbn [fst snd]. rewrite unsigned_lit by (unfold PGSZ in *; lia).
        apply Z.ltb_ge. unfold FLOOR2, PGSZ in *. lia.
    + rewrite Emo', m_vmmaps_with_brk_next. exact HLIM.
    + intros b l E. rewrite Emo', m_vmmaps_with_brk_next. exact (BRpost _ b l E).
  - rewrite Ersp in SH. unfold eff0 in SH. assert (Er : r = Z_to_bv 64 pbrk) by (inversion SH; reflexivity).
    assert (Er' : r = vm_brk h) by (rewrite Er, <- Ebrk; apply Z_to_bv_bv_unsigned). clear Er. subst r.
    destruct (brk_model_next_same h (Z_to_bv 64 req)) as (_ & Emaps & _).
    split; [|split].
    + rewrite Emo', m_vmmaps_with_brk_next, Emaps, lcnt_brk_post. exact C.
    + rewrite Emo', m_vmmaps_with_brk_next. exact HLIM.
    + intros b l E. rewrite Emo', m_vmmaps_with_brk_next. exact (BRpost _ b l E).
Qed.

Lemma ln2_mmap_core L mo mo' len z :
  LN2 L mo -> 0 < len < LEN_MAX ->
  ((is_err z = true /\ vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo))
   \/ (is_err z = false /\ 0 <= z < 2^64 /\ z + mmap_len len < 2^64
       /\ vm_maps (m_vmmaps mo') = (Z_to_bv 64 z, Z_to_bv 64 (mmap_len len)) :: vm_maps (m_vmmaps mo))) ->
  vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo) ->
  forall prot, prot = PROT_NONE \/ prot = PROT_RW -> LN2 (event_post L (EMmap 0 len prot MAPF) z) mo'.
Proof.
  intros HL Hlen CASES Elim Ebrk prot Hprot. rewrite (mm_post_eq L len prot z Hprot).
  pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  destruct CASES as [[-> E]|(NE & Hz & Hz2 & E)].
  - apply (LN2_frame L _ mo); [exact HL| exact E| exact Elim| exact Ebrk| reflexivity| reflexivity].
  - rewrite NE. pose proof HL as (C & HLIM & HBR). split; [|split].
    + rewrite E, kcnt_cons, (live_at_went z len) by lia.
      destruct Hprot as [-> | ->]; cbn [Z.eqb PROT_NONE PROT_RW Pos.eqb].
      * rewrite lcnt_add_meta. replace (mabove (z, len, 0)) with (gabove (z, len)) by reflexivity. lia.
      * rewrite lcnt_add_group. lia.
    + rewrite Elim. exact HLIM.
    + intros b l Hb. rewrite Ebrk.
      destruct Hprot as [-> | ->]; cbn [Z.eqb PROT_NONE PROT_RW Pos.eqb] in Hb; exact (HBR b l Hb).
Qed.

Lemma ln2_mmap_rw L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN2 L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_RW MAPF) mo rsp mo' evs -> dec_mmap len [] rsp = Some x ->
  LN2 (event_post L (EMmap 0 len PROT_RW MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  pose proof alloc_ceiling_lt as Hcl.
  destruct (nstep_dec_mmap len [] mo rsp mo' evs ltac:(lia) ltac:(lia) (kl_top _ _ _ HK) ltac:(constructor) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. apply (ln2_mmap_core L mo mo len _ HL ltac:(unfold LEN_MAX; lia)); [| reflexivity| reflexivity| right; reflexivity].
    left. split; [apply is_err_neg; unfold ENOMEM; lia| reflexivity].
  - destruct Hx as (Hok & _ & _ & E).
    pose proof Hok as Hok2. apply mmap_addr_ok_true in Hok2 as [(A1 & A2 & A3) _].
    apply (ln2_mmap_core L mo mo' len _ HL ltac:(unfold LEN_MAX; lia)); [| rewrite E; reflexivity| rewrite E; reflexivity| right; reflexivity].
    right. destruct (mmap_ok_not_err _ _ _ Hok ltac:(lia)) as [NE Ha]. split; [exact NE|]. split; [exact Ha|].
    split; [ceil_bounds; lia|]. rewrite E. reflexivity.
Qed.

Lemma ln2_mmap_none L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN2 L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_NONE MAPF) mo rsp mo' evs -> dec_mmap_none len [] rsp = Some x ->
  LN2 (event_post L (EMmap 0 len PROT_NONE MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  pose proof alloc_ceiling_lt as Hcl.
  destruct (nstep_dec_mmap_none len [] mo rsp mo' evs ltac:(lia) ltac:(lia) (kl_top _ _ _ HK) ltac:(constructor) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. apply (ln2_mmap_core L mo mo len _ HL ltac:(unfold LEN_MAX; lia)); [| reflexivity| reflexivity| left; reflexivity].
    left. split; [apply is_err_neg; unfold ENOMEM; lia| reflexivity].
  - destruct Hx as (Hok & _ & E).
    pose proof Hok as Hok2. apply mmap_addr_ok_true in Hok2 as [(A1 & A2 & A3) _].
    apply (ln2_mmap_core L mo mo' len _ HL ltac:(unfold LEN_MAX; lia)); [| rewrite E; reflexivity| rewrite E; reflexivity| left; reflexivity].
    right. destruct (mmap_ok_not_err _ _ _ Hok ltac:(lia)) as [NE Ha]. split; [exact NE|]. split; [exact Ha|].
    split; [ceil_bounds; lia|]. rewrite E. reflexivity.
Qed.

Lemma ln2_mmap_fixed L pbrk mo rsp mo' evs cur z :
  KL L pbrk mo -> LN2 L mo -> ld_brk L = BPGuard cur ->
  nstep (NMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) mo rsp mo' evs ->
  LN2 (event_post L (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) z) mo'.
Proof.
  intros HK HL Hph Hst. pose proof alloc_ceiling_lt as Hcl.
  pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg & Hceil & (e0 & He0 & He0l & He0h) & Dg & Dm).
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
  set (a := round_up_pg cur) in *.
  assert (Ha : a = cur). { subst a. apply round_up_pg_aligned. rewrite Ecur. exact S2. }
  set (h := m_vmmaps mo) in *. set (aw := Z_to_bv 64 a). set (nw := Z_to_bv 64 PGSZ).
  assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia).
  assert (Un : bv_unsigned nw = PGSZ) by (subst nw; apply unsigned_lit; unfold PGSZ; lia).
  assert (Hrf : region_free (vm_reserved h) aw nw = true).
  { apply region_free_out. intros e He. rewrite Ua, Un, Ha, Ecur. pose proof (kl_resv_top _ _ _ HK e He) as D0. fold h in D0.
    destruct D0 as [D|[_ D]]; [left; exact D| right; unfold PGSZ in *; lia]. }
  assert (Hmc : map_contains (vm_maps h) aw nw = true).
  { unfold map_contains. apply existsb_exists. exists e0. split; [exact He0|]. rewrite Ua, Un. unfold elo, ehi in *.
    rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; lia). reflexivity. }
  pose proof (nstep_mmap_fixed_inv a mo rsp mo' evs (kl_top _ _ _ HK) ltac:(lia) ltac:(lia) ltac:(rewrite Ha, Ecur; exact S2) Hrf Hmc Hst) as (_ & _ & x & Hd & Hx).
  fold h aw nw in Hx.
  assert (POST : event_post L (EMmap a PGSZ PROT_NONE MAPFX) z = set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)) by reflexivity.
  rewrite POST. pose proof HL as (C & HLIM & HBR).
  destruct x as [e| |e]; [destruct Hx| |destruct Hx].
  unfold LN2. rewrite Hx. split; [|split].
  - exact C.
  - exact HLIM.
  - intros b l E. cbn in E. injection E as <- <-. rewrite Ha. exact Ecur.
Qed.

Lemma ln2_munmap L pbrk mo rsp mo' evs a l0 len z :
  KL L pbrk mo -> LN2 L mo -> In (a, l0) (ld_groups L) -> (len = l0 \/ len = round_up_pg l0) ->
  nstep (NMunmap a len) mo rsp mo' evs ->
  LN2 (event_post L (EMunmap a len) z) mo'.
Proof.
  intros HK HL Hin Hlen Hst. pose proof alloc_ceiling_lt as Hcl.
  pose proof (kl_groups _ _ _ HK a l0 Hin) as (A1 & A2 & A3 & A4 & A5 & A6). unfold LEN_MAX in A1.
  pose proof (mmap_len_ge l0 ltac:(lia)) as ML.
  assert (Hnn : mmap_len (mmap_len l0) = mmap_len l0) by (apply mmap_len_of_aligned; [lia| apply mmap_len_aligned]).
  rewrite round_up_pg_eq in Hlen. fold (mmap_len l0) in Hlen.
  assert (Hlen3 : 0 < len < 2^64 /\ mmap_len len = mmap_len l0).
  { destruct Hlen as [-> | ->]; [split; [lia| reflexivity]| split; [lia| exact Hnn]]. }
  destruct Hlen3 as [Hlen1 Hlen2].
  assert (Hdpw : dpw (vm_maps (m_vmmaps mo))) by (apply pwdisj_dpw; exact (proj2 (kl_wf _ _ _ HK))).
  assert (Hnz : forall e, In e (vm_maps (m_vmmaps mo)) -> (0 < bv_unsigned (snd e))%Z /\ (dhi e <= 2^64)%Z).
  { intros e He. destruct (proj1 (kl_wf _ _ _ HK) e He) as [W1 W2]. unfold elo, ehi in W1, W2. unfold dhi. lia. }
  pose proof (nstep_munmap_exact a len l0 mo rsp mo' evs A2 ltac:(unfold PGSZ in A3; exact A3) ltac:(lia) A4 Hlen1 Hlen2 A5 Hdpw Hnz Hst) as (Emaps & Elim & Ebrk).
  unfold went, wz in A5.
  change (event_post L (EMunmap a len) z) with (set_groups (g_remove a (ld_groups L)) L).
  pose proof HL as (C & HLIM & HBR). split; [|split].
  - rewrite Emaps.
    pose proof (kcnt_map_remove _ _ _ A5) as K. rewrite (live_at_went a l0) in K by lia.
    pose proof (kl_distinct _ _ _ HK) as ND. apply List.NoDup_app_remove_r in ND.
    rewrite (lcnt_remove_group L a l0 ND Hin). lia.
  - rewrite Elim. exact HLIM.
  - intros b l E. rewrite Ebrk. exact (HBR b l E).
Qed.

Lemma ln2_mprotect L pbrk mo rsp mo' evs b l k z :
  KL L pbrk mo -> LN2 L mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  nstep (NMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) mo rsp mo' evs ->
  LN2 (event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z) mo'.
Proof.
  intros HK HL Hin Hk Hst. pose proof alloc_ceiling_lt as Hcl.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). unfold LEN_MAX in A1.
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  destruct (nstep_dec_mprotect (b + (1 + k) * PGSZ) PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(vm_compute; reflexivity) Hst) as (_ & _ & x & _ & Hx).
  assert (Emaps : vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo)).
  { destruct x as [e|[|]]; [destruct Hx as [_ ->]; reflexivity| destruct Hx as (_ & _ & _ & E); rewrite E; reflexivity| rewrite Hx; reflexivity]. }
  assert (Ekeep : vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo)).
  { destruct x as [e|[|]]; [destruct Hx as [_ ->]; split; reflexivity| destruct Hx as (_ & _ & _ & E); rewrite E; split; reflexivity| rewrite Hx; split; reflexivity]. }
  apply (LN2_frame L _ mo); [exact HL| exact Emaps| exact (proj1 Ekeep)| exact (proj2 Ekeep)| |];
    unfold event_post; destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); rewrite ?lcnt_bump; reflexivity.
Qed.

End WithCeiling.
