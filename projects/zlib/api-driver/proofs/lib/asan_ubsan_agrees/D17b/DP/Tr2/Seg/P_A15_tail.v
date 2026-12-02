(*                       the MACHINE pieces of ARM 15 after the calls (r2 PLAIN pin, symbol plus offset): the note
   (target_run+0x39e8), the returns from inflateReset (+0x174c) and inflateReset2 (+0x2ef8), the register restore
   (+0x39dc), the inlined dsl_hset (K_INF copy, loop +0x3204, hit +0x39d0, join +0x39d8) and the post (+0x3a04 ..
   +0x3ac8, then the accounting tail P_ACCT). Ports of the 11-15 D17b/DP/Sp/P_resetO_head.v (op15_note / op15_r0back /
   op15_r2back / op15_hsjoin / op15_post) and D17b/DP/Sp/H_hsetP.v (hset_updP .. hslot_close_miss l.30-140; Site_2d08
   l.142-232). The hset helpers are image-free and have no built r2 twin: restated under their 11-15 names (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A15_head.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the note (+0x39e8): dsl_note(V, fmt, which, wb, rc), which = s0, wb = s2, rc = s4 *)
(* ===================================================================== *)
Lemma a15_note : forall (Q : machine_state -> Prop) (SP : Z) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A15_FMT) which wb rc x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 x10 x11 x12 x13 x14 x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_NOTE_AT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_A15_RET_NOTE, P_A15_FMT, P_A15_NOTE_AT in *.
  (* auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s0 ; mv a3,s2 ; mv a4,s4 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** back from inflateReset (+0x174c): mv s4,a0 ; li s0,0 ; j +0x39e8 ; the note *)
Lemma a15_r0back : forall (Q : machine_state -> Prop) (SP : Z) (wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A15_FMT)
                   (Z_to_bv 64 0) wb rc x15 x16 x17 wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   wb x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_RET_R0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_A15_RET_R0 in *.
  zstep. zstep. zstep. eapply a15_note. exact K.
Qed.

(** +0x39dc: mv s3,s10 ; mv s10,s6 ; mv s6,s11 (the loop registers the Reset2 path parked), then the note *)
Lemma a15_restore : forall (Q : machine_state -> Prop) (SP : Z) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A15_FMT) which wb rc x15 x16 x17
                   wb x26 rc x21 x27 x23 x24 x25 x22 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 x10 x11 x12 x13 x14 x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_RESTORE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_A15_RESTORE in *.
  zstep. zstep. zstep. eapply a15_note. exact K.
Qed.

(** back from inflateReset2 (+0x2ef8): rc != 0 -> mv s4,a0 ; li s0,1 ; j +0x39dc (wb = the old s2) |
    rc = 0 -> addw a0,s3,64 ; li a2,16 ; add a1,sp,728 ; the inlined dsl_hset's loop head *)
Lemma a15_r2back : forall (Q : machine_state -> Prop) (SP nwb : Z) (wb : word) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 -> -2^31 <= nwb + 64 < 2^31 ->
  (rcz <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A15_FMT)
                    (Z_to_bv 64 1) wb (Z_to_bv 64 rcz) x15 x16 x17 wb x26 (Z_to_bv 64 rcz) x21 x27 x23 x24 x25 x22 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (nwb + 64)) (Z_to_bv 64 (SP + 728)) (Z_to_bv 64 16) x13 x14 x15 x16 x17
                    wb (Z_to_bv 64 nwb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 P_A15_HS_LOOP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   wb (Z_to_bv 64 nwb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_RET_R2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC NWB KF KO. unfold P_A15_RET_R2, P_A15_HS_LOOP in *.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. br_t B0. try clear B0.
    (* +0x31f8: addw a0,s3,64 ; li a2,16 ; add a1,sp,728 ; falls into the loop head *)
    do 3 zstep.
    rewrite (nwb64O nwb NWB). apply KO. reflexivity.
  - br_f_by B0 ltac:(apply (land64_nz15 rcz); [lia| exact R0| exact B0]). all: try clear B0.
    (* +0x2efc: mv s4,a0 ; li s0,1 ; j +0x39dc *)
    zstep. zstep. zstep.
    eapply a15_restore. apply KF. exact R0.
Qed.

(** the inlined dsl_hset's join (+0x39d8; s4 = 0): mv s2,s3 ; the restore ; the note *)
Lemma a15_hsjoin : forall (Q : machine_state -> Prop) (SP : Z) (which nwbw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_A15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A15_FMT) which nwbw (Z_to_bv 64 0) x15 x16 x17
                   nwbw x26 (Z_to_bv 64 0) x21 x27 x23 x24 x25 x22 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 nwbw (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_HS_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_A15_HS_JOIN in *.
  zstep. eapply a15_restore. exact K.
Qed.

(** back from the note (+0x3a04): snez s11,s4 ; j +0x3ac8 ; add s4,sp,712 ; the accounting tail (P_ACCT) *)
Lemma a15_post : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 (SP + 712)) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_A15_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_A15_RET_NOTE, P_ACCT in *.
  (* snez s11,s4 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x3ac8 ; add s4,sp,712 *)
    zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz15 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** ** the kit's hset_scan on (kind, p, n) triples (H_hsetP.v l.30-73, restated:    )                *)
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

(** slot j out of the array, the rest kept closed (H_hsetP.v l.79-94) *)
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

(** the hit: slot j's n replaced, the array closed again (H_hsetP.v l.105-129) *)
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

(** no hit among all 16: nothing changed (H_hsetP.v l.132-140) *)
Lemma hslot_close_miss : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (kind old n : Z),
  vmc_wf v -> hset_updP (firstn 16 (mv_h v)) kind old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  VAT psegs m vA (hset_vmcP v kind old old n).
Proof.
  intros m vA v kind old n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold hset_vmcP. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
  apply (proj2 (VAT_hsplit psegs m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
Qed.

(* ===================================================================== *)
(** ** THE K_INF hset copy inlined in arm 15 (r2): loop +0x3204, miss step +0x3218, hit +0x39d0, join +0x39d8
      (H_hsetP.v Site_2d08 l.142-232 at the r2 offsets; same registers: PTR = a1, NVAL = a0, CNT = a2, T = a3,
      KREG = a4, OLD = s1; s4 = 0 on both exits) *)
(* ===================================================================== *)
Lemma a15_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 4 old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 4 old old n) ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P_A15_HS_JOIN) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 P_A15_HS_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
  unfold P_A15_HS_LOOP, P_A15_HS_JOIN in *. unfold VSIZE in VB.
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

(** THE K_INF COPY from its loop head with j = 0 (H_hsetP.hsetP_2d08 at the r2 offsets) *)
Lemma a15_hset : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 4 old old n) ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P_A15_HS_JOIN) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 P_A15_HS_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
  destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
  replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
  change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
  apply (a15_hset_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
Qed.
