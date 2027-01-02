(*                      D17b/DP/Tr2/Pf/P_A13_walk.v = the MACHINE PIECES of arm 13 (OP_DEF_RESET) inlined in target_run on the
   r2 plain pin (api r2         ,             plain         , lps         ),                 11-15                            
   (op13_s0 l.101-119, op13_s1 l.121-301, op13_join l.303-331, op13_note l.333-354, op13_noted l.356-368) and
   D17b/DP/Sp/P_dresetO_hs.v (hsetP_2744_loop l.36-99, hsetP_2744 l.101-117), with the r2 offsets, frame and registers.
   The image-free helpers of 11-15 D17b/DP/Sp/H_hsetP.v (l.30-140: hset_updP .. hslot_close_miss) are restated here under
   the same names (RULING    ; owner         switch to its Tr2/Sp/H_hsetP when built).
   r2 code (symbol + offset), what changed from 11-15:
     target_run+0xcf0  hn := 0 at SPF+280 ; a0 = V = SPF+520 ; a1 = SPF+280 ; jal want_def                     (op13_s0_r2)
     target_run+0xd00  beqz a0 -> target_run+0x1758 (li s11,2 ; j target_run+0x3acc) ; mv s0,a0 ; jal deflateReset (op13_s1_r2)
     target_run+0xd0c  mv a2,a0 ; beqz a0 -> target_run+0xd18 ; j target_run+0x2e88 ;
                       target_run+0xd18 ld a0,280(sp) ; and a0,a0,-257 ; li a3,16 ; add a1,sp,728                 (op13_join_r2)
     target_run+0xd28  the inlined dsl_hset scan (K_DEF): PTR a1, NVAL a0, CNT a3, T a4, KREG a5, OLD s0; the hit
                       target_run+0xd3c j +0x2e84 ; +0x2e84 sd a0,0(a1) ; both exits at target_run+0x2e88       (hsetR2_loop)
     target_run+0x2e88 ld a3,96(s0) (adler) ; snez s11,a2 ; a1 = "def_reset rc=%d adler=%08lx\n" ; a0 = V ;
                       jal dsl_note                                                                             (op13_note_r2)
     target_run+0x2ea0 j target_run+0x3acc (the accounting tail, P_ACCT)                                        (op13_noted_r2)
   No flag read, no keep call (r2 dsl.c fa6ddf48 l.1181-1192). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST: pws *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DR_ENTRY : Z := (addr! (AddrP.f_target_run + 0xcf0)).       (** = P_ARM_ENTRY 13 *)
Definition P_DR_RET_WD : Z := (addr! (AddrP.f_target_run + 0xd00)).      (** ra of the jal want_def *)
Definition P_DR_RET_RESET : Z := (addr! (AddrP.f_target_run + 0xd0c)).   (** ra of the jal deflateReset *)
Definition P_DR_SKIP : Z := (addr! (AddrP.f_target_run + 0x1758)).       (** li s11,2 ; j P_ACCT *)
Definition P_DR_HS_LOOP : Z := (addr! (AddrP.f_target_run + 0xd28)).     (** the inlined dsl_hset's loop head (K_DEF copy) *)
Definition P_DR_HS_NEXT : Z := (addr! (AddrP.f_target_run + 0xd40)).     (** the scan's miss: next slot *)
Definition P_DR_NOTE_AT : Z := (addr! (AddrP.f_target_run + 0x2e88)).    (** the note's piece = the scan's join *)
Definition P_DR_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2ea0)).   (** ra of the jal dsl_note *)
Definition P_DR_FMT : Z := AddrP.a_target_run_68.                        (** "def_reset rc=%d adler=%08lx\n" *)

Lemma P_DR_ENTRY_arm : P_DR_ENTRY = P_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

(** (11-15 P_dresetO_head.land64_nz13, l.85-91) *)
Lemma land64_nz13 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** (11-15 P_dresetO_head.land_m257P, l.95-99) *)
Lemma land_m257P : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(* ===================================================================== *)
(** ** 11-15 H_hsetP.v l.30-140, restated (RULING    ): the kit's hset scan on (kind, p, n) triples *)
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

(* ===================================================================== *)
(** ** the arm's own machine pieces (r2)                                  *)
(* ===================================================================== *)

(** target_run+0xcf0: hn := 0 at SPF + 280 ; want_def(V, &hn) *)
Lemma op13_s0_r2 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option BvBase.byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DR_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DR_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_DR_ENTRY, P_DR_RET_WD, P_TR_FRAME in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** target_run+0xd00: back from want_def (a0 = the stream word): NULL -> s11 = 2, the accounting tail; else deflateReset(s) *)
Lemma op13_s1_r2 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DR_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_deflateReset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DR_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KR. unfold P_DR_RET_WD, P_DR_RET_RESET, P_ACCT in *.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.
    (* target_run+0x1758: li s11,2 ; j P_ACCT *)
    zstep. zstep. apply KS. reflexivity.
  - br_f B0. try clear B0.
    (* mv s0,a0 ; jal deflateReset *)
    zstep. zstep. apply KR. exact PNZ.
Qed.

(** target_run+0xd0c: the return of deflateReset (a0 = rc): a2 = rc ; rc <> 0 -> the note's piece | hn & ~DEF_USED in a0,
    the scan's setup (a1 = the first slot's n cell = SPF + 728, a3 = 16) and its loop head *)
Lemma op13_join_r2 : forall (Q : machine_state -> Prop) (SP rcz hnv : Z) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 (Z_to_bv 64 rcz) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DR_NOTE_AT) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.land hnv (-257))) (Z_to_bv 64 (SP + 728)) (Z_to_bv 64 0) (Z_to_bv 64 16) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DR_HS_LOOP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DR_RET_RESET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HR MI HN K1 K0. unfold P_DR_RET_RESET, P_DR_NOTE_AT, P_DR_HS_LOOP, P_TR_FRAME in *.
  (* mv a2,a0 ; beqz a0 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
    (* target_run+0xd18: ld a0,280(sp) ; and a0,a0,-257 ; li a3,16 ; add a1,sp,728 *)
    zstep. zstep. zstep. zstep.
    rewrite (land_m257P hnv HR). apply K0. reflexivity.
  - br_f_by B0 ltac:(apply (land64_nz13 rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    (* j target_run+0x2e88 *)
    zstep. apply K1. exact RNZ.
Qed.

(** the inlined dsl_hset scan (K_DEF copy at target_run+0xd28), from slot j on (11-15 hsetP_2744_loop) *)
Lemma hsetR2_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 3 old old n = None ->
  rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
  mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y13 y14 y15 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) y11 x12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P_DR_NOTE_AT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) x12 (Z_to_bv 64 (16 - Z.of_nat j)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 P_DR_HS_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
  unfold P_DR_HS_LOOP, P_DR_NOTE_AT in *. unfold VSIZE in VB.
  pose proof (wmono_refl psegs m) as WM.
  destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
  destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
  remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
  replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
  pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
  (* the shared continuation at target_run+0xd40: slot j missed *)
  assert (NEXT : forall x14' x15' : word, ((kj =? 3) && (pj =? old))%bool = false ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) x12 (Z_to_bv 64 (16 - Z.of_nat j)) x14' x15' x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xd40))) fc None m (seg_rom psegs))).
  { intros x14' x15' MISS.
    pose proof (hset_updP_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
    (* add a3,a3,-1 ; add a1,a1,24 ; bnez a3 *)
    zstep. zstep. zstep.
    destruct (Nat.eq_dec j 15) as [J15|JLT].
    - br_f K9. try clear K9.
      (* j target_run+0x2e88 *)
      zstep.
      apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
    - br_t K9. try clear K9.
      replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
      replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
      eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
  (* lw a4,-16(a1) ; li a5,3 ; bne a4,a5 *)
  zstep. rewrite (sx32_small kj) by lia.
  zstep. zstep.
  destruct (Z.eq_dec kj 3) as [EK|NK].
  2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
  br_f K1. try clear K1.
  (* ld a4,-8(a1) ; bne a4,s0 *)
  zstep. zstep.
  destruct (Z.eq_dec pj old) as [EP|NP].
  2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
  br_f K2. try clear K2. subst kj pj.
  (* j target_run+0x2e84 ; sd a0,0(a1): the rest of V kept boxed so the store's step transports only slot j *)
  zstep.
  pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
  zstep.
  destruct KEEP as (VLO & VPRE & VPOST & VHI).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"]
  end.
  apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
  subst hA. eapply (hslot_close_hit m _ vA v j pre post 3 old n nj); try eassumption.
  all: try (unfold VSIZE; lia).
  all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
Qed.

(** THE K_DEF COPY at target_run+0xd28, from its loop head with j = 0 (11-15 hsetP_2744) *)
Lemma hsetR2 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y13 y14 y15 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) y11 x12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 P_DR_NOTE_AT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) x12 (Z_to_bv 64 16) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 P_DR_HS_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
  destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
  replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
  change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
  apply (hsetR2_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
Qed.

(** target_run+0x2e88: the note: a3 = strm->adler ; s11 = (rc != 0) ; a1 = the format ; a0 = V ; (a2 = rc) ; jal dsl_note *)
Lemma op13_note_r2 : forall (Q : machine_state -> Prop) (SP pv rcz : Z) (aw : word) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= pv -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (pv + 96) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DR_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_DR_FMT) (Z_to_bv 64 rcz) aw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 (Z_to_bv 64 rcz) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DR_NOTE_AT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 RC C96 K. unfold P_DR_NOTE_AT, P_DR_RET_NOTE, P_DR_FMT, P_TR_FRAME in *.
  pose proof (rw_cells_bound _ _ _ _ C96) as CB. cbn [cells_size csize] in CB.
  (* ld a3,96(s0) ; snez s11,a2 *)
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* auipc a0 ; add a1 = fmt ; add a0,sp,520 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz13 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(** target_run+0x2ea0: back from dsl_note: the accounting tail *)
Lemma op13_noted_r2 : forall (Q : machine_state -> Prop) (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DR_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_DR_RET_NOTE, P_ACCT in *.
  zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** 11-15 H_hsetP.v l.236-325 (the relation section HsetRelP), restated (RULING    ), and 11-15 P_dresetO_tail.v
    l.91-92 (set_nth_set_nth13) *)
(* ===================================================================== *)
Definition hset_cP (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).

Lemma set_nth_set_nth13 : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Section HsetRelP.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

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

  Lemma vm_rel_hsetP : forall PAY CFG (d : dstate bptr DslZlib.zt DslZlib.zobj) c i e' k p n,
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

  Lemma hsetP_rel : forall PAY CFG (d : dstate bptr DslZlib.zt DslZlib.zobj) (c : vmc) (i : N) (e' : handle DslZlib.zobj) (p n' : Z),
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
