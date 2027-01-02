(*                          (          ): D17b/DP/Tr2/Sp/H_hsetP.v = the 11-15 w2 D17b/DP/Sp/H_hsetP.v retargeted to r2: imports Sp/PSpFrame -> Tr2/PSpFrame and D17b/DslSpec/ArmStmtP -> D17b/DP/Tr2/ArmStmtP; Section Site_2d08 (arm 15's inlined K_INF dsl_hset copy) moved to its r2 place by the offset table 11-15 target_run+0x2d08 / +0x2d1c / +0x3680 / +0x3688 -> r2 target_run+0x3204 / +0x3218 / +0x39d0 / +0x39d8 (the r2 copy is the 11-15 one instruction for instruction, same registers a1 a2 a3 a4 a0 s1 s4). Lemma names unchanged (the 2d08 in them is the 11-15 name). The r2 plain pin has five more inlined copies (K_DEF, at target_run+0xd28, +0xf94, +0x14c4, +0x1c2c, +0x2430), walked by their arms with the helpers here. *)
(* unit-d            (G2 ORIG_S; owner by        's word, about       ): THE HSET SITE on the ORIGINAL plain image.
   target_run inlines dsl_hset(V, kind, p, p, n); this text holds        's patched DP/Sp/H_hsetP.v image-free parts
   verbatim (the hset_updP / hslot helpers and the relation section HsetRelP) and the inline copies by target_run
   offset. Copies so far: the K_INF copy at +0x3204 (arm 15). The K_DEF copies are added as         sends them. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** the kit's hset_scan on (kind, p, n) triples (H_hset.hset_upd / hset_vmc, restated) *)
(* ===================================================================== *)
Fixpoint hset_updP (hs : list (Z * Z * Z)) (kind old newp n : Z) : option (list (Z * Z * Z)) :=
  match hs with
  | [] => None
  | (k, p, m) :: hs' => if (k =? kind) && (p =? old) then Some ((k, newp, n) :: hs')
                       else match hset_updP hs' kind old newp n with Some t => Some ((k, p, m) :: t) | None => None end
  end.
Definition hset_vmcP (v : vmc) (kind old newp n : Z) : vmc :=
  match hset_updP (mv_h v) kind old newp n with Some hs => VmCells.set_h v hs | None => v end.

Lemma hset_updP_length : forall hs kind old newp n t, hset_updP hs kind old newp n = Some t -> length t = length hs.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t H; cbn [hset_updP] in H; [discriminate|].
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. reflexivity. }
  destruct (hset_updP hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. cbn. f_equal. eapply IH. exact E.
Qed.
Lemma hset_updP_wf : forall hs kind old newp n t, Forall h_wf hs -> zu64 newp -> zu64 n -> hset_updP hs kind old newp n = Some t -> Forall h_wf t.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t WF Hp Hn H; cbn [hset_updP] in H; [discriminate|].
  inversion WF as [|e l We Wl]; subst.
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. constructor; [| exact Wl]. cbn in We |- *. tauto. }
  destruct (hset_updP hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. constructor; [exact We|]. eapply IH; [exact Wl | exact Hp | exact Hn | exact E].
Qed.
Lemma hset_wfP : forall v kind old newp n, vmc_wf v -> zu64 newp -> zu64 n -> vmc_wf (hset_vmcP v kind old newp n).
Proof.
  intros v kind old newp n WF Hp Hn. unfold hset_vmcP. destruct (hset_updP (mv_h v) kind old newp n) as [t|] eqn:E; [|exact WF].
  pose proof (hset_updP_length _ _ _ _ _ _ E) as L. pose proof (hset_updP_wf _ _ _ _ _ _ (wf_h v WF) Hp Hn E) as W.
  destruct WF; split; cbn; try assumption. rewrite L. assumption.
Qed.
Lemma hset_updP_app_none : forall pre post kind old newp n,
  hset_updP pre kind old newp n = None ->
  hset_updP (pre ++ post) kind old newp n = match hset_updP post kind old newp n with Some t => Some (pre ++ t) | None => None end.
Proof.
  induction pre as [|[[k p] m] pre IH]; intros post kind old newp n H; cbn [hset_updP app] in *.
  - destruct (hset_updP post kind old newp n); reflexivity.
  - destruct ((k =? kind) && (p =? old))%bool; [discriminate|].
    destruct (hset_updP pre kind old newp n) eqn:E; [discriminate|]. rewrite (IH post kind old newp n E).
    destruct (hset_updP post kind old newp n); reflexivity.
Qed.
Lemma hset_updP_snoc_none : forall pre e kind old newp n,
  hset_updP pre kind old newp n = None -> (let '(k, p, m) := e in (k =? kind) && (p =? old))%bool = false ->
  hset_updP (pre ++ [e]) kind old newp n = None.
Proof.
  intros pre [[k p] m] kind old newp n H He. rewrite hset_updP_app_none by exact H. cbn [hset_updP]. rewrite He. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the machine: one inlined copy's loop, from slot j on                *)
(* ===================================================================== *)
(** the slot-j facts every copy's loop step uses: slot j out of the array, the rest kept closed *)
Lemma hslot_open : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat),
  vmc_wf v -> (j < 16)%nat -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) ->
  exists pre post kj pj nj, mv_h v = pre ++ (kj, pj, nj) :: post /\ length pre = j
    /\ 0 <= kj < 2^31 /\ 0 <= pj < 2^64 /\ 0 <= nj < 2^64
    /\ rw_cells psegs m (vA + 192) (hcells pre)
    /\ rw_cells psegs m (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kj); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pj); C8 (Z_to_bv 64 nj)]
    /\ rw_cells psegs m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post).
Proof.
  intros m vA v j WF Hj VH. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  destruct (nth_error (mv_h v) j) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
  destruct (nth_error_split (mv_h v) j _ NE) as (pre & post & SPLIT & LPRE).
  pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
  destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
  rewrite SPLIT in VH. apply (hcells_split3 psegs) in VH. destruct VH as (VPRE & VE & VPOST). rewrite LPRE in VE, VPOST.
  unfold hcell in VE. exists pre, post, kj, pj, nj. do 2 (split; [assumption|]). do 3 (split; [lia|]). split; [exact VPRE|]. split; [exact VE| exact VPOST].
Qed.

Lemma firstn_split_at : forall {X} (l pre post : list X) (e : X), l = pre ++ e :: post ->
  firstn (length pre) l = pre /\ firstn (S (length pre)) l = pre ++ [e].
Proof.
  intros X l pre post e ->. split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
  - rewrite firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity.
Qed.

(** the hit: slot j's n replaced, the array closed again *)
Lemma hslot_close_hit : forall (m m' : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat) (pre post : list (Z * Z * Z)) (kind old n nj : Z),
  vmc_wf v -> mv_h v = pre ++ (kind, old, nj) :: post -> length pre = j -> hset_updP pre kind old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells pre) ->
  rw_cells psegs m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  0 < vA -> vA + VSIZE <= 2^64 ->
  munch [(vA + 192 + 24 * Z.of_nat j + 16, vA + 192 + 24 * Z.of_nat j + 24)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kind); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 old); C8 (Z_to_bv 64 n)] ->
  VAT psegs m' vA (hset_vmcP v kind old old n).
Proof.
  intros m m' vA v j pre post kind old n nj WF SPLIT LPRE NONE VLO VPRE VPOST VHI VP VB MU WM VE'. subst j. unfold VSIZE in VB.
  pose proof (wf_h_len v WF) as HL.
  assert (UPD : hset_updP (mv_h v) kind old old n = Some (pre ++ (kind, old, n) :: post)).
  { rewrite SPLIT, hset_updP_app_none by exact NONE. cbn [hset_updP]. rewrite !Z.eqb_refl. reflexivity. }
  unfold hset_vmcP. rewrite UPD.
  assert (HL' : length (pre ++ (kind, old, n) :: post) = NHANDLES) by (rewrite <- HL, SPLIT, !length_app; reflexivity).
  apply (proj2 (VAT_hsplit psegs m' vA (VmCells.set_h v (pre ++ (kind, old, n) :: post)) HL')).
  assert (LPRE : (length pre < 16)%nat) by (unfold NHANDLES in HL; rewrite SPLIT, length_app in HL; cbn in HL; lia).
  cbn [mv_h VmCells.set_h]. split; [| split].
  - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
  - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, old, n) post)). split; [| split].
    + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM | cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia].
    + unfold hcell. exact VE'.
    + eapply rw_cells_transport; [exact VPOST | exact MU | exact WM | cbn; lia].
  - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
Qed.

(** no hit among all 16: nothing changed *)
Lemma hslot_close_miss : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (kind old n : Z),
  vmc_wf v -> hset_updP (firstn 16 (mv_h v)) kind old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  VAT psegs m vA (hset_vmcP v kind old old n).
Proof.
  intros m vA v kind old n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold hset_vmcP. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
  apply (proj2 (VAT_hsplit psegs m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
Qed.

Section Site_2d08.
  (** the K_INF copy inlined in target_run (arm 15, the Reset2 path on rc = 0), on the ORIGINAL plain image:
        +0x3204 lw a3,-16(a1) ; li a4,4 ; bne a3,a4,+0x3218 ; ld a3,-8(a1) ; beq a3,s1,+0x39d0 ;
        +0x3218 add a2,a2,-1 ; add a1,a1,24 ; bnez a2,+0x3204 ; li s4,0 ; j +0x39d8
        +0x39d0 li s4,0 ; sd a0,0(a1) ; (falls into) +0x39d8 = JOIN.
      PTR = a1, NVAL = a0, CNT = a2, T = a3, KREG = a4 (li 4 every round), OLD = s1; s4 = 0 on both exits.
      The patched copy at dsl_step + 0x1f74 (       's hsetP_1f74) with these registers. *)
  Definition P_HS_2d08_LOOP : Z := (addr! (AddrP.f_target_run + 0x3204)).
  Definition P_HS_2d08_JOIN : Z := (addr! (AddrP.f_target_run + 0x39d8)).

  Lemma hsetP_2d08_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 4 old old n = None ->
    rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
    mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 4 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_2d08_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_2d08_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold P_HS_2d08_LOOP, P_HS_2d08_JOIN in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegs m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    (* the shared continuation at +0x3218: slot j missed *)
    assert (NEXT : forall x13' x14' : word, ((kj =? 4) && (pj =? old))%bool = false ->
      evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) x13' x14' x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3218))) fc None m (seg_rom psegs))).
    { intros x13' x14' MISS.
      pose proof (hset_updP_snoc_none pre (kj, pj, nj) 4 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      (* add a2,-1 ; add a1,24 ; bnez a2 *)
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. zstep. zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    (* lw a3,-16(a1) ; li a4,4 ; bne a3,a4 *)
    zstep. rewrite (sx32_small kj) by lia.
    zstep. zstep.
    destruct (Z.eq_dec kj 4) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 4) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    (* ld a3,-8(a1) ; beq a3,s1 *)
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_f K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_t K2. try clear K2. subst kj pj.
    (* +0x39d0: li s4,0 ; sd a0,0(a1): the rest of V kept boxed so the store's step transports only slot j *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep. zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hit m _ vA v j pre post 4 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  (** THE K_INF COPY at +0x3204, from its loop head with j = 0 *)
  Lemma hsetP_2d08 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 4 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_2d08_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_2d08_LOOP) fc None m (seg_rom psegs)).
  Proof.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (hsetP_2d08_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_2d08.


(* ===================================================================== *)
(** ** the relation (A_hset.hset_siteA's V-level half, U -> P)            *)
(* ===================================================================== *)
(** slot i's triple replaced, V-side *)
Definition hset_cP (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).

Section HsetRelP.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the scan hits slot i *)
  Lemma hset_updP_at : forall (hs : list (Z * Z * Z)) (i : nat) (k p n : Z),
    (i < length hs)%nat -> (let '(k0, p0, _) := nth i hs (0, 0, 0) in k0 = k /\ p0 = p) ->
    (forall j, (j < i)%nat -> let '(kj, pj, _) := nth j hs (0, 0, 0) in ~ (kj = k /\ pj = p)) ->
    hset_updP hs k p p n = Some (set_nth i hs (k, p, n)).
  Proof.
    induction hs as [|[[k0 p0] n0] hs IH]; intros i k p n Hi Hat Hb; cbn in Hi; [lia|].
    destruct i as [|i].
    - cbn in Hat. destruct Hat as [-> ->]. cbn [hset_updP]. rewrite !Z.eqb_refl. reflexivity.
    - cbn [hset_updP]. pose proof (Hb 0%nat ltac:(lia)) as H0. cbn in H0.
      destruct (Z.eqb_spec k0 k); destruct (Z.eqb_spec p0 p); try (exfalso; tauto); cbn [andb];
      (rewrite (IH i k p n ltac:(lia) Hat (fun j Hj => Hb (S j) ltac:(lia))); reflexivity).
  Qed.

  Lemma hs_rel_setP : forall (hs : list (handle DslZlib.zobj)) cs i e' c',
    hs_rel hp hs cs -> h_rel hp e' c' -> hs_rel hp (set_nth i hs e') (set_nth i cs c').
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e' c' R Hc; cbn in R |- *; try contradiction; try exact I.
    - destruct R as [_ R']. split; [exact Hc| exact R'].
    - destruct R as [R1 R']. split; [exact R1| apply IH; assumption].
  Qed.

  Lemma vm_rel_hsetP : forall PAY CFG (d : DS) c i e' k p n,
    vm_rel hp PAY CFG d c -> h_rel hp e' (k, p, n) ->
    vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cP c i k p n).
  Proof.
    intros PAY CFG d c i e' k p n R Hc. unfold hset_cP. rewrite set_nthN_set_nth.
    pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    unfold vm_rel. destruct d; destruct c; cbn in *.
    repeat (split; [assumption|]). split; [| split; assumption].
    apply hs_rel_setP; assumption.
  Qed.

  Lemma pws_nthP : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
  Proof.
    intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
  Qed.

  Lemma hset_cP_pws : forall c i k p n, (N.to_nat i < length (mv_h c))%nat -> nthN i (pws c) 0 = p -> pws (hset_cP c i k p n) = pws c.
  Proof.
    intros c i k p n Hi E. unfold hset_cP, pws in *.
    replace (mv_h (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)))) with (set_nth (N.to_nat i) (mv_h c) (k, p, n)) by reflexivity.
    rewrite nthN_nth in E. remember (mv_h c) as hs eqn:EHS. clear EHS. remember (N.to_nat i) as j eqn:EJ. clear EJ.
    revert j Hi E. induction hs as [|[[k0 p0] n0] hs IH]; intros j Hj E; cbn in Hj; [lia|].
    destruct j as [|j]; cbn in E |- *; [rewrite E; reflexivity| f_equal; apply IH; [lia| exact E]].
  Qed.

  (** THE RELATION STEP: when slot i holds (kind, p) and no earlier slot of that kind holds the word p, a copy's update
      (H_hsetP.hsetP_*: VAT at [hset_vmcP c kind p p n']) is slot i's, and the relation holds for the D-state whose
      slot i is any handle e' of that kind with n = n' over the same word *)
  Lemma hsetP_rel : forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle DslZlib.zobj) (p n' : Z),
    vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    hset_vmcP c (h_kind e') p p n' = hset_cP c i (h_kind e') p n'
    /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cP c i (h_kind e') p n')
    /\ vmc_wf (hset_cP c i (h_kind e') p n') /\ pws (hset_cP c i (h_kind e') p n') = pws c.
  Proof.
    intros PAY CFG d c i e' p n' REL WF WFC Hi Ep Ek FIRST En Hp Pr Nr Kr.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (hs_rel_length hp _ _ HSR) as HL. rewrite (vw_h_len _ WF) in HL.
    set (k := h_kind e') in *.
    assert (UPD : hset_updP (mv_h c) k p p n' = Some (set_nth (N.to_nat i) (mv_h c) (k, p, n'))).
    { apply hset_updP_at; [lia| |].
      - pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth (N.to_nat i) (mv_h c) (0, 0, 0)) as [[ki pi] ni] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        split; [rewrite R1, <- nthN_nth; exact Ek|]. rewrite nthN_nth, pws_nthP, EC in Ep. exact Ep.
      - intros j Hj. pose proof (hs_rel_nth hp _ _ j h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth j (mv_h c) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        intros [Ek' Ep']. apply (FIRST (N.of_nat j) ltac:(lia)).
        + rewrite nthN_nth, Nat2N.id. rewrite <- R1. exact Ek'.
        + rewrite nthN_nth, Nat2N.id, pws_nthP, EC. exact Ep'. }
    assert (EH : hset_vmcP c k p p n' = hset_cP c i k p n') by (unfold hset_vmcP, hset_cP; rewrite UPD; reflexivity).
    split; [exact EH|].
    split; [apply vm_rel_hsetP; [exact REL| cbn; repeat split; try reflexivity; try exact Hp; lia]|].
    split; [rewrite <- EH; apply hset_wfP; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    apply hset_cP_pws; [lia| exact Ep].
  Qed.
End HsetRelP.
