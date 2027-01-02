(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_HSET : Z := AddrUS.f_dsl_hset.

 
Fixpoint hset_upd (hs : list (Z * Z * Z)) (kind old newp n : Z) : option (list (Z * Z * Z)) :=
  match hs with
  | [] => None
  | (k, p, m) :: hs' => if (k =? kind) && (p =? old) then Some ((k, newp, n) :: hs')
                       else match hset_upd hs' kind old newp n with Some t => Some ((k, p, m) :: t) | None => None end
  end.
Definition hset_vmc (v : vmc) (kind old newp n : Z) : vmc :=
  match hset_upd (mv_h v) kind old newp n with Some hs => set_h v hs | None => v end.

Lemma hset_upd_length : forall hs kind old newp n t, hset_upd hs kind old newp n = Some t -> length t = length hs.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t H; cbn [hset_upd] in H; [discriminate|].
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. reflexivity. }
  destruct (hset_upd hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. cbn. f_equal. eapply IH. exact E.
Qed.
Lemma hset_upd_wf : forall hs kind old newp n t, Forall h_wf hs -> zu64 newp -> zu64 n -> hset_upd hs kind old newp n = Some t -> Forall h_wf t.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t WF Hp Hn H; cbn [hset_upd] in H; [discriminate|].
  inversion WF as [|e l We Wl]; subst.
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. constructor; [| exact Wl]. cbn in We |- *. tauto. }
  destruct (hset_upd hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. constructor; [exact We|]. eapply IH; [exact Wl | exact Hp | exact Hn | exact E].
Qed.
Lemma hset_wf : forall v kind old newp n, vmc_wf v -> zu64 newp -> zu64 n -> vmc_wf (hset_vmc v kind old newp n).
Proof.
  intros v kind old newp n WF Hp Hn. unfold hset_vmc. destruct (hset_upd (mv_h v) kind old newp n) as [t|] eqn:E; [|exact WF].
  pose proof (hset_upd_length _ _ _ _ _ _ E) as L. pose proof (hset_upd_wf _ _ _ _ _ _ (wf_h v WF) Hp Hn E) as W.
  destruct WF; split; cbn; try assumption. rewrite L. assumption.
Qed.

 
Lemma hset_upd_app_none : forall pre post kind old newp n,
  hset_upd pre kind old newp n = None ->
  hset_upd (pre ++ post) kind old newp n = match hset_upd post kind old newp n with Some t => Some (pre ++ t) | None => None end.
Proof.
  induction pre as [|[[k p] m] pre IH]; intros post kind old newp n H; cbn [hset_upd app] in *.
  - destruct (hset_upd post kind old newp n); reflexivity.
  - destruct ((k =? kind) && (p =? old))%bool; [discriminate|].
    destruct (hset_upd pre kind old newp n) eqn:E; [discriminate|]. rewrite (IH post kind old newp n E).
    destruct (hset_upd post kind old newp n); reflexivity.
Qed.
Lemma hset_upd_snoc_none : forall pre e kind old newp n,
  hset_upd pre kind old newp n = None -> (let '(k, p, m) := e in (k =? kind) && (p =? old))%bool = false ->
  hset_upd (pre ++ [e]) kind old newp n = None.
Proof.
  intros pre [[k p] m] kind old newp n H He. rewrite hset_upd_app_none by exact H. cbn [hset_upd]. rewrite He. reflexivity.
Qed.

Definition dsl_hset_post (x1 x2 x3 x4 x8 x9 x11 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (kind old newp n : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 192, vA + 576)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ VAT psegsUS m' vA (hset_vmc v kind old newp n).

 
 
 
Lemma hslot_open : forall (m : word -> option byte) (vA : Z) (v : vmc) (j : nat),
  vmc_wf v -> (j < 16)%nat -> rw_cells psegsUS m (vA + 192) (hcells (mv_h v)) ->
  exists pre post kj pj nj, mv_h v = pre ++ (kj, pj, nj) :: post /\ length pre = j
    /\ 0 <= kj < 2^31 /\ 0 <= pj < 2^64 /\ 0 <= nj < 2^64
    /\ rw_cells psegsUS m (vA + 192) (hcells pre)
    /\ rw_cells psegsUS m (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kj); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pj); C8 (Z_to_bv 64 nj)]
    /\ rw_cells psegsUS m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post).
Proof.
  intros m vA v j WF Hj VH. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  destruct (nth_error (mv_h v) j) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
  destruct (nth_error_split (mv_h v) j _ NE) as (pre & post & SPLIT & LPRE).
  pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
  destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
  rewrite SPLIT in VH. apply (hcells_split3 psegsUS) in VH. destruct VH as (VPRE & VE & VPOST). rewrite LPRE in VE, VPOST.
  unfold hcell in VE. exists pre, post, kj, pj, nj. do 2 (split; [assumption|]). do 3 (split; [lia|]). split; [exact VPRE|]. split; [exact VE| exact VPOST].
Qed.

Lemma firstn_split_at : forall {X} (l pre post : list X) (e : X), l = pre ++ e :: post ->
  firstn (length pre) l = pre /\ firstn (S (length pre)) l = pre ++ [e].
Proof.
  intros X l pre post e ->. split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
  - rewrite firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity.
Qed.

 
Lemma hslot_close_hit : forall (m m' : word -> option byte) (vA : Z) (v : vmc) (j : nat) (pre post : list (Z * Z * Z)) (kind old newp n nj : Z),
  vmc_wf v -> mv_h v = pre ++ (kind, old, nj) :: post -> length pre = j -> hset_upd pre kind old newp n = None ->
  rw_cells psegsUS m vA (vcells_lo v) -> rw_cells psegsUS m (vA + 192) (hcells pre) ->
  rw_cells psegsUS m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post) -> rw_cells psegsUS m (vA + 576) (vcells_hi v) ->
  0 < vA -> vA + VSIZE <= 2^64 ->
  munch [(vA + 192 + 24 * Z.of_nat j + 8, vA + 192 + 24 * Z.of_nat j + 24)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kind); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 newp); C8 (Z_to_bv 64 n)] ->
  VAT psegsUS m' vA (hset_vmc v kind old newp n).
Proof.
  intros m m' vA v j pre post kind old newp n nj WF SPLIT LPRE NONE VLO VPRE VPOST VHI VP VB MU WM VE'. subst j. unfold VSIZE in VB.
  pose proof (wf_h_len v WF) as HL.
  assert (UPD : hset_upd (mv_h v) kind old newp n = Some (pre ++ (kind, newp, n) :: post)).
  { rewrite SPLIT, hset_upd_app_none by exact NONE. cbn [hset_upd]. rewrite !Z.eqb_refl. reflexivity. }
  unfold hset_vmc. rewrite UPD.
  assert (HL' : length (pre ++ (kind, newp, n) :: post) = NHANDLES) by (rewrite <- HL, SPLIT, !length_app; reflexivity).
  apply (proj2 (VAT_hsplit psegsUS m' vA (set_h v (pre ++ (kind, newp, n) :: post)) HL')).
  assert (LPRE : (length pre < 16)%nat) by (unfold NHANDLES in HL; rewrite SPLIT, length_app in HL; cbn in HL; lia).
  cbn [mv_h set_h]. split; [| split].
  - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
  - apply (proj2 (hcells_split3 psegsUS _ (vA + 192) pre (kind, newp, n) post)). split; [| split].
    + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM | cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia].
    + unfold hcell. exact VE'.
    + eapply rw_cells_transport; [exact VPOST | exact MU | exact WM | cbn; lia].
  - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
Qed.

 
Lemma hslot_close_miss : forall (m : word -> option byte) (vA : Z) (v : vmc) (kind old newp n : Z),
  vmc_wf v -> hset_upd (firstn 16 (mv_h v)) kind old newp n = None ->
  rw_cells psegsUS m vA (vcells_lo v) -> rw_cells psegsUS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsUS m (vA + 576) (vcells_hi v) ->
  VAT psegsUS m vA (hset_vmc v kind old newp n).
Proof.
  intros m vA v kind old newp n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold hset_vmc. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
  apply (proj2 (VAT_hsplit psegsUS m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
Qed.

Section Proof.
  Variables (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (kind old newp n : Z) (m : word -> option byte).
  Hypothesis WF : vmc_wf v.
  Hypothesis AL : vA mod 8 = 0.
  Hypothesis VP : 0 < vA.
  Hypothesis VB : vA + VSIZE <= 2^64.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis HO : 0 <= old < 2^64.
  Hypothesis HP : zu64 newp.
  Hypothesis HN : zu64 n.
  Hypothesis MI : mem_inv psegsUS m.

  Let POST := dsl_hset_post x1 x2 x3 x4 x8 x9 (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n)
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v kind old newp n m.

   
  Lemma hset_loop : forall (k : nat) (j : nat) (x7 : word),
    (16 - j = k)%nat -> (j < 16)%nat ->
    hset_upd (firstn j (mv_h v)) kind old newp n = None ->
    rw_cells psegsUS m vA (vcells_lo v) -> rw_cells psegsUS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsUS m (vA + 576) (vcells_hi v) ->
    evt psegsUS POST
      (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 384) x7 x8 x9 (Z_to_bv 64 vA)
               (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) (Z_to_bv 64 (24 * Z.of_nat j))
               (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (vA + 200)) x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_hset + 0x18))) fc None m (seg_rom psegsUS)).
  Proof.
    induction k as [|k IH]; intros j x7 Hk Hj NONE VLO VH VHI; [lia|].
    pose proof VB as VB'. unfold VSIZE in VB'. unfold zu64 in HP, HN.
    pose proof (wmono_refl psegsUS m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    pose proof (munch_refl [(hA + 8, hA + 24)] m) as MU.
     
    assert (NEXT : forall x7' : word, ((kj =? kind) && (pj =? old))%bool = false ->
      evt psegsUS POST
        (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 384) x7' x8 x9 (Z_to_bv 64 vA)
                 (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) (Z_to_bv 64 (24 * Z.of_nat j))
                 (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (vA + 200)) x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_hset + 0x34))) fc None m (seg_rom psegsUS))).
    { intros x7' MISS.
      pose proof (hset_upd_snoc_none pre (kj, pj, nj) kind old newp n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
       
      zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. clear K9.
         
        zstep. unfold POST, dsl_hset_post. apply evt_done.
        do 8 eexists. split; [reflexivity|].
        split; [apply munch_refl|]. split; [exact WM|]. split; [exact MI|].
        eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. clear K9.
        replace (24 * Z.of_nat j + 24) with (24 * Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact NONE1| exact VLO| exact VH| exact VHI| lia]. }
     
    zstep. br_f K0. clear K0.
     
    zstep. rewrite <- EhA.
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    2: { br_t K1. clear K1. apply NEXT. replace (kj =? kind) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. clear K1.
     
    zstep. replace (vA + 200 + 24 * Z.of_nat j) with (hA + 8) by lia.
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_f K2. clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_t K2. clear K2. subst kj pj.
     
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep. replace (vA + 24 * Z.of_nat j) with (hA + -192) by lia.
    zstep. zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsUS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
     
    zstep. unfold POST, dsl_hset_post. apply evt_done.
    do 8 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia|].
    split; [exact WM'|]. split; [exact MI'|].
    subst hA. eapply (hslot_close_hit m _ vA v j pre post kind old newp n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  Lemma dsl_hset_spec_ : forall (x5 x6 x7 x15 x16 x17 : word),
    VAT psegsUS m vA v ->
    evt psegsUS POST
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n)
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_HSET) fc None m (seg_rom psegsUS)).
  Proof.
    intros x5 x6 x7 x15 x16 x17 V. pose proof VB as VB'. unfold VSIZE in VB'.
    destruct (proj1 (VAT_hsplit psegsUS m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    unfold U_DSL_HSET.
     
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
     
    zstep. zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    apply (hset_loop 16 0 x7); [reflexivity| lia| reflexivity| exact VLO| exact VH| exact VHI].
  Qed.
End Proof.

Lemma dsl_hset_spec : forall (vA : Z) (v : vmc) (kind old newp n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  0 <= kind < 2^31 -> 0 <= old < 2^64 -> zu64 newp -> zu64 n -> mem_inv psegsUS m ->
  evt psegsUS (dsl_hset_post x1 x2 x3 x4 x8 x9 (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v kind old newp n m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n)
             x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_HSET) fc None m (seg_rom psegsUS)).
Proof.
  intros vA v kind old newp n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    V WF AL VP VB HK HO HP HN MI.
  eapply dsl_hset_spec_; eassumption.
Qed.
