(*                       small PURE lemmas the r2 arm 8 machine pieces use that no BUILT r2 module provides yet, copied
   under the SAME NAMES (lead's    ) from their 11-15 sources (w2 plain sources), with no image constant:
     le8_Z_to_bv, le4_Z_to_bv               : Lib/CellBridge.v:76,82 (CellBridge vos-only on r2)
     hset_updP .. hslot_close_miss          : D17b/DP/Sp/H_hsetP.v:30-140 (      's Tr2/Sp/H_hsetP not built yet)
   obyte / u8_pre / flag_* come from the BUILT r2 twins D17b/DP/Tr2/Sp/P_u16_u64 and P_aflag (      ,       PARTIAL-L4),
   re-exported here. To be replaced by the built twins when they exist. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.   (* the r2 image segments psegs *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Export P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** Lib/CellBridge.v:76,82 *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- Step.store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Mem.Z_to_le_bytes_mod 8 v 64). lia.
Qed.

Lemma le4_Z_to_bv : forall v, le4 (Z_to_bv 64 v) = Z_to_le_bytes 4 v.
Proof.
  intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Mem.Z_to_le_bytes_mod 4 v 64). lia.
Qed.

(** ** H_hsetP.v:30-140: the kit's hset_scan on (kind, p, n) triples, and one inlined copy's loop step facts *)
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

Lemma hslot_close_miss : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (kind old n : Z),
  vmc_wf v -> hset_updP (firstn 16 (mv_h v)) kind old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  VAT psegs m vA (hset_vmcP v kind old old n).
Proof.
  intros m vA v kind old n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold hset_vmcP. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
  apply (proj2 (VAT_hsplit psegs m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
Qed.
