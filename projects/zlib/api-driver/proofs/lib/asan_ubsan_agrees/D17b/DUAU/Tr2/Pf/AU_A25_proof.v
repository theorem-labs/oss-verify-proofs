(*                      (segment AU_A25, row              ): target_run segment AU_A25 = ARM 25 (end) on the r2 ASAN+UBSAN
   build (api r2         , pin             api-driver.asan-ubsan 82286177, lps         ), RA-1 EDITION 2 statement
                    (D17b/DUAU/Tr2/Seg/AU_A25.v, md5         ): AU_A25_stmt = ArmStmtA.arm_stmtAxB 25 at the AU instance
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   Closing theorem: AU_A25_proof (Section Arm25Inst; hypotheses confirmed by                   , in order: Z25, RL
   (LibRepA.rep_lawsA at the instance; the four librep / hp laws by LibRepAP.LIB_LAWS_A_ok RL), LAWS (AsanLawsA_r2),
   KILL_DEF / KILL_INF (the 11-15 destructor contracts over ArmStmtA.kill_stmtA), NSITE (Sites.note_siteA_r2), HCLR
   (Sites.dsl_hclear_segA_r2), BK25 / BKK25 (ArmBudA's budget keeps at 25,    )).
   Route (R1): the BODY of the 11-15       Both DUA/Sp/A_endA.end_A, ported by symbol + offset onto the INLINED AU arm (no
   dsl_step frame: entry target_run+0xfb0 = A_ARM_ENTRY 25, exit the join target_run+0x3648 = A_ARM_EXIT):
   PART 1 the machine walk (au25_head .. au25_tail0, footprint form over LibA/ExecF.evtF);
   PART 2 the arm-only model lemmas of the 11-15 Both ArmKit25A (RULING     copies);
   PART 3 the top: the placed AU sites (dsl_flag / dsl_u8 proofs, HCLR, NSITE, the destructors, acct_tailK_r2's
   tail_generic), the arm-level helpers (closeVS, pslotsA / pscratchA_presF, EXIT25, entry_sitesA), end_A : arm_stmtA 25,
   end_A_xB : arm_stmtAxB 25 (ArmBudA.arm_stmtAxB_of0), AU_A25_proof at the instance.
   The arm-level helper block (bytes_at / wr_at / rw_cells / shz0 / shw _presF, client_shA, pslotsA / pscratchA_presF,
   VSw / dj_VS / VS_warm / closeVS, account_keepA, EXIT25, entry_sitesA) is written here; its shared home for the next AU
   rows is          's D17b/DUAU/Tr2/Sp/ArmTopKitA v2 (from this block's cut, md5         ; EXIT25 there as exit_genA).
   This row keeps its own copies (lemma restatements,    ;                   ). VSw is a Local Notation here, its body
   word for word ArmTopKitA v2's VSw: the one VSw Definition is the kit's, ArmTopKitA v2 is its home (                  ).
   Symbol + offset only. *)

(* ====================================================================== *)
(** * PART 1: the machine walk (src/AU_A25_walkF.v) *)
(* ====================================================================== *)
(*                       the MACHINE WALK of target_run segment AU_A25 = ARM 25 (end) on the r2 ASAN+UBSAN pin (api r2         ,
               asan-ubsan 82286177, lps         ;            ). Route:          's r2 UBSan arm-25 walk (published inside
                                       ), itself the 11-15 plain P_tr_N.v walk: the AU arm has the r2 UBSan shape
   (dsl_flag, dsl_u8, dsl_hclear, dsl_note out of line;                     no sanitizer site inside arm 25), with the AU
   register roles (           item 9: V = s10, &V.h[0] = s4 at an arm entry, op k in s6; this arm: flag in s2, kind in s3,
   rc in s4 before the shared tail). Each lemma ends at a callee's entry or at the shared tail; the callee contracts and the
   tail are the composition's. Symbol + offset only.
   The r2 AU code (              asan-ubsan, dis/au_target_run_c.dis):
     +0xfb0  mv a0,s10 ; jal dsl_flag                                                              (au25_head)
     +0xfb8  mv s2,a0 ; seqz s3,a0 ; addi s3,s3,3 ; mv a0,s10 ; jal dsl_u8                           (au25_kind)
     +0xfcc  li a2,16 ; the          scan +0xfd0..+0xff8 over s4 (bne -> +0xff0 ; j +0x2558)          (au25_scan, au25_loop)
     +0xffc  not found: bnez s2 -> +0x1004 ("def", j +0x283c) / j +0x2834 ("inf") ; +0x283c fmt ; a0 = V ; a3 = 0 ;
             jal dsl_note (ra +0x2850)                                                               (au25_scan)
     +0x2558 found: mv a0,s10 ; jal dsl_hclear (a1 = slot, ra +0x2560)                               (au25_loop)
     +0x2560 beqz s2 -> +0x2810 ("inf") / +0x2564 ("def", j +0x2818) ; fmt ; a3 = 1 ; a0 = V ; jal dsl_note (ra +0x282c)
                                                                                                     (au25_found_note)
     +0x2850 j +0x35ec ; li s4,2 -> the shared tail +0x35f0                                          (au25_tail2)
     +0x282c li s4,0 ; j +0x35f0                                                                     (au25_tail0) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (evtF zstep, brF_t / brF_f) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the arm's labels (symbol + offset), its callees, its strings *)
Definition AU25_ENTRY : Z := (addr! (AddrAU.f_target_run + 0xfb0)).
Definition AU25_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0xfb8)).     (** ra of [jal dsl_flag] (+0xfb4) *)
Definition AU25_RET_U8 : Z := (addr! (AddrAU.f_target_run + 0xfcc)).       (** ra of [jal dsl_u8] (+0xfc8) *)
Definition AU25_LOOP : Z := (addr! (AddrAU.f_target_run + 0xfd0)).         (** the scan's       *)
Definition AU25_NOTFOUND : Z := (addr! (AddrAU.f_target_run + 0xffc)).     (** the scan's fall-through *)
Definition AU25_RET_HCLEAR : Z := (addr! (AddrAU.f_target_run + 0x2560)).  (** ra of [jal dsl_hclear] (+0x255c) *)
Definition AU25_RET_NOTE1 : Z := (addr! (AddrAU.f_target_run + 0x282c)).   (** ra of the dropped = 1 [jal dsl_note] (+0x2828) *)
Definition AU25_RET_NOTE0 : Z := (addr! (AddrAU.f_target_run + 0x2850)).   (** ra of the dropped = 0 [jal dsl_note] (+0x284c) *)
Definition AU25_TAIL : Z := (addr! (AddrAU.f_target_run + 0x35f0)).        (** the shared accounting tail (rc in s4) *)
Definition AU_DSL_FLAG : Z := AddrAU.f_dsl_flag.
Definition AU_DSL_U8 : Z := AddrAU.f_dsl_u8.
Definition AU_DSL_HCLEAR : Z := AddrAU.f_dsl_hclear.
Definition AU_DSL_NOTE : Z := AddrAU.f_dsl_note.
Definition AU25_FMT : Z := AddrAU.d___str__71.       (** "end kind=%s dropped=%d\n" *)
Definition AU25_STR_DEF : Z := AddrAU.d___str__72.   (** "def" *)
Definition AU25_STR_INF : Z := AddrAU.d___str__73.   (** "inf" *)
Definition au25_str (fv : Z) : Z := if fv =? 0 then AU25_STR_INF else AU25_STR_DEF.

(** ** pure helpers (          ; 11-15 w2                             , as          's UBSan walk; the DU twin is
    D17b/DU/Tr2/Sp/P_mut_lib, whose image modules are DU's, so the AU walk states them over no image) *)
Definition hkd (e : Z * Z * Z) : Z := fst (fst e).
Fixpoint mscan (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let slot := (start + i) mod 16 in
            if hkd (nth (Z.to_nat slot) hs hzero) =? kind then Some slot else mscan k' (i + 1) start kind hs
  end.
Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma nth_error_nth_lt {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (List.nth_error_nth' l d H). reflexivity. Qed.

(* ====================================================================== *)
(** ** au25_head: +0xfb0 mv a0,s10 ; jal dsl_flag *)
(* ====================================================================== *)
Lemma au25_head : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x26 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU_DSL_FLAG) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU25_ENTRY, AU25_RET_FLAG, AU_DSL_FLAG in *.
  zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** au25_kind: back from dsl_flag (+0xfb8, a0 = the flag): s2 = flag, s3 = 3 + (flag == 0), a0 = V, jal dsl_u8 *)
(* ====================================================================== *)
Lemma au25_kind : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (fv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (fv = 0 \/ fv = 1) ->
  evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9 x26 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fv) (Z_to_bv 64 (4 - fv)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU_DSL_U8) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_RET_FLAG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FV K. unfold AU25_RET_FLAG, AU25_RET_U8, AU_DSL_U8 in *.
  destruct FV as [-> | ->]; zstep; zstep; zstep; zstep; zstep; exact K.
Qed.

(* ====================================================================== *)
(** ** au25_loop: the scan +0xfd0..+0xff8: a0 = start + i (unreduced), a2 = 16 - i, s3 = kind, s4 = &V.h[0] *)
(* ====================================================================== *)
Lemma au25_loop : forall (k : nat) (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (hA b i kind : Z) (hs : list (Z * Z * Z))
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hA -> hA + 384 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hA 384 ->
  rw_cells psegs m hA (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
  0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
  (* not found: falls through to +0xffc *)
  (mscan k i b kind hs = None -> forall (y10 y11 y13 y14 : word),
     evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 0) y13 y14 x15 x16 x17
                          x18 (Z_to_bv 64 kind) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AU25_NOTFOUND) fc None m (seg_rom psegs))) ->
  (* found: +0xfec j +0x2558 ; mv a0,s10 ; jal dsl_hclear with a1 = slot *)
  (forall (slot : Z) (y12 y13 y14 : word), mscan k i b kind hs = Some slot ->
     evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_HCLEAR) x2 x3 x4 x5 x6 x7 x8 x9 x26 (Z_to_bv 64 slot) y12 y13 y14 x15 x16 x17
                          x18 (Z_to_bv 64 kind) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AU_DSL_HCLEAR) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (b + i)) x11 (Z_to_bv 64 (Z.of_nat k)) x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 kind) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros HA0 HAB RRNG RW HL HWF BR I0 IK KP KI KN KF; [lia|].
  unfold AU25_LOOP, AU25_NOTFOUND, AU25_RET_HCLEAR, AU_DSL_HCLEAR in *.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nth_lt; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegs m hA (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegs m hA pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
  (* andi a1,a0,15 ; slli a3,a1,3 ; slli a4,a1,5 ; sub a4,a4,a3 ; add a4,s4,a4 ; lw a3,0(a4) *)
  zstep. rewrite land15_mod by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (hA + ?e)] =>
    replace (hA + e) with (hA + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
  remember (hA + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
  (* bne a3,s3 -> +0xff0 ; else j +0x2558 *)
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - brF_f Br. clear Br. subst kd.
    (* j +0x2558 ; mv a0,s10 ; jal dsl_hclear *)
    zstep. zstep. zstep.
    eapply (KF slot). cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
  - brF_t Br. clear Br. destruct KEEP as [_ RW]. clear VE.
    (* addiw a2,a2,-1 ; addi a0,a0,1 ; bnez a2 *)
    zstep. try rewrite (swrap32_id (Z.of_nat (S k) - 1)) by lia. try rewrite (swrap32_id (Z.of_nat (S k) + -1)) by lia.
    replace (Z.of_nat (S k) + -1) with (Z.of_nat k) by lia. zstep. zstep.
    destruct k as [|k'].
    + brF_f Br. clear Br.
      change (Z.of_nat 0) with 0.
      eapply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). reflexivity.
    + brF_t Br. clear Br. replace (b + i + 1) with (b + (i + 1)) by lia.
      eapply (IH Q RNG hA b (i + 1) kind hs m F fc); try first [exact RW| exact RRNG| exact HL| exact HWF| lia].
      * intros NF y10 y11 y13 y14. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' y12 y13 y14 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

(* ====================================================================== *)
(** ** au25_scan: back from dsl_u8 (+0xfcc, a0 = the start byte) .. the scan .. dsl_note (not found) | dsl_hclear (found) *)
(* ====================================================================== *)
Lemma au25_scan : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (fv b hA : Z) (hs : list (Z * Z * Z)) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (fv = 0 \/ fv = 1) -> 0 <= b < 256 -> 0 <= hA -> hA + 384 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hA 384 ->
  rw_cells psegs m hA (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
  let kind := 4 - fv in
  (* exit A: no live handle of the kind: at dsl_note with (V, fmt, kind string, 0), ra = +0x2850 *)
  (forall (y14 : word), mscan 16 0 b kind hs = None ->
     evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_NOTE0) x2 x3 x4 x5 x6 x7 x8 x9 x26 (Z_to_bv 64 AU25_FMT) (Z_to_bv 64 (au25_str fv)) (Z_to_bv 64 0)
                          y14 x15 x16 x17 (Z_to_bv 64 fv) (Z_to_bv 64 kind) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AU_DSL_NOTE) fc None m (seg_rom psegs))) ->
  (* exit B: a handle of the kind at [slot]: at dsl_hclear with (V, slot), ra = +0x2560 *)
  (forall (slot : Z) (y12 y13 y14 : word), mscan 16 0 b kind hs = Some slot ->
     evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_HCLEAR) x2 x3 x4 x5 x6 x7 x8 x9 x26 (Z_to_bv 64 slot) y12 y13 y14 x15 x16 x17
                          (Z_to_bv 64 fv) (Z_to_bv 64 kind) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AU_DSL_HCLEAR) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fv) (Z_to_bv 64 (4 - fv)) (Z_to_bv 64 hA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_RET_U8) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FV BR HA0 HAB RRNG RW HL HWF. cbv zeta. intros KA KB.
  unfold AU25_RET_U8 in *.
  (* li a2,16 ; then the scan *)
  zstep.
  replace (Z_to_bv 64 b : word) with (Z_to_bv 64 (b + 0) : word) by (f_equal; lia).
  replace (Z_to_bv 64 16 : word) with (Z_to_bv 64 (Z.of_nat 16) : word) by reflexivity.
  eapply (au25_loop 16 _ RNG hA b 0 (4 - fv) hs); try first [exact RW| exact RRNG| exact HL| exact HWF| lia].
  - (* not found: +0xffc bnez s2 -> +0x1004 "def" (j +0x283c) ; else j +0x2834 "inf" ; +0x283c fmt ; a0 = V ; a3 = 0 ; jal dsl_note *)
    intros NF y10 y11 y13 y14. unfold AU25_NOTFOUND, AU25_RET_NOTE0, AU_DSL_NOTE, AU25_FMT, au25_str, AU25_STR_DEF, AU25_STR_INF in *.
    zstep. destruct FV as [-> | ->].
    + brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KA; eassumption.
    + brF_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KA; eassumption.
  - intros slot y12 y13 y14 FD. eapply KB; eassumption.
Qed.

(* ====================================================================== *)
(** ** au25_found_note: back from dsl_hclear / the destructor (+0x2560): the dropped = 1 note's arguments *)
(* ====================================================================== *)
Lemma au25_found_note : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (fv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (fv = 0 \/ fv = 1) ->
  evtF psegs RNG Q (MS (mkR (Z_to_bv 64 AU25_RET_NOTE1) x2 x3 x4 x5 x6 x7 x8 x9
                       x26 (Z_to_bv 64 AU25_FMT) (Z_to_bv 64 (au25_str fv)) (Z_to_bv 64 1) x14 x15 x16 x17
                       (Z_to_bv 64 fv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU_DSL_NOTE) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_RET_HCLEAR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FV K.
  unfold AU25_RET_HCLEAR, AU25_RET_NOTE1, AU_DSL_NOTE, AU25_FMT, au25_str, AU25_STR_DEF, AU25_STR_INF in *.
  zstep. destruct FV as [-> | ->].
  - brF_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  - brF_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** the two rc exits into the shared accounting tail (target_run+0x35f0, rc in s4) *)
(* ====================================================================== *)
Lemma au25_tail2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_TAIL) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_RET_NOTE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU25_RET_NOTE0, AU25_TAIL in *.
  zstep. zstep. exact K.
Qed.

Lemma au25_tail0 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_TAIL) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AU25_RET_NOTE1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU25_RET_NOTE1, AU25_TAIL in *.
  zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** * PART 2: the arm-only model lemmas,     copies (src/AU_A25_kit.v) *)
(* ====================================================================== *)
(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                               ,                 11-15 ASan+UBSan text                              (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: D17b/Both/DUA/Sp/X ->
   D17b/DUAU/Tr2/Sp/X, Both/D6A/X -> DUAU/Tr2/D6A/X, Both/DUA/Zi/X -> DUAU/Tr2/Zi/X; AddrA -> AddrAU, DAImg -> DAUImg), 11-15
   addresses in comments shown as [a1115].
   RETARGET r1: (draft: the literals the porter listed are not yet retargeted) *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               both twin of                    (template md5         ); made by                         *)
(*         (the ASan arm model kit, first cut,           ;          ): the aptrA twins of the U arm-model pieces      
   arm 25 cites, generated by                               from env14's DU/Sp/A26_sim.v         , DU/Sp/U_tr_N.v         , DslSpec/ArmKitP.v         , DU/Sp/U_fr_note.v         , DU/Sp/A26_model.v         , DU/Sp/U_mutD.v           the line ranges copied in dependency
   order, the driver model's pointer type bptr -> the ASan model's aptr (Spec.AsanCtrl), the VM representation VmRepA and
   the arm records ArmSpecA. U's u8D / choiceD / dkeep / u8_sim / zbyte_at_to_bytes are NOT restated: the laid A-layer
   twins (A_hsiteS.u8DA, A_hsiteA's choiceDA / dkeepA / u8_simA / zbyte_at_to_bytesA) are used by name. Nothing else
   differs; every proof is the U text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.   (* r2: H_flag's image-free names (flag_val, flag_vmc, flag_ok) live in the placed DU site, as in my AU flag proof *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteA.   (* LAST: u8DA, choiceDA, dkeepA, u8_simA *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.

(* ---- DU/Sp/A26_sim.v a9d37576 lines 27-48 ---- *)
Ltac dvcbn :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_saw_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_last_rc
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_failed OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_base OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_op_off OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_fe OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_cfg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_terse OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_step_max OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_budget OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_steps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_skip OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_saw_liberr
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_last_rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_chk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_fail OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_failed OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_base OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_written OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_digest OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_live OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_arena_calls
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_sched32 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t].
Ltac dvcbn_in H :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_saw_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_last_rc
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_failed OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_base OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_op_off OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_fe OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_cfg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_terse OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_step_max OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_budget OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_steps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_liberr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_skip OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_saw_liberr
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_last_rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_chk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_fail OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_failed OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_base OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_written OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_digest OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_live OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_arena_calls
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_sched32 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel in E1 |- *; dvcbn_in E1; dvcbn; vmcbn_in E1; vmcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Implicit Types (d : DS).
(* dkeepA (A_hsiteA's) is a preorder *)
Lemma dkeepA_refl : forall (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeepA_trans : forall (d1 d2 d3 : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d1 d2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d2 d3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeepA in *. intuition congruence. Qed.
(* ---- DU/Sp/U_tr_N.v bf974895 lines 53-99 ---- *)
Fixpoint hdrop_scan (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, _, _) => if k =? kind then Some (t mod 16) else hdrop_scan hs (t + 1) c' kind
            | None => None
            end
  end.

Lemma hdrop_scan_some : forall hs t c kind slot, hdrop_scan hs t c kind = Some slot ->
  0 <= slot < 16 /\ exists p n, nth_error hs (Z.to_nat slot) = Some (kind, p, n).
Proof.
  intros hs t c kind. revert t. induction c as [|c IH]; intros t slot H; cbn [hdrop_scan] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k kind) as [->|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia|]. exists p, n. exact E.
  - exact (IH _ _ H).
Qed.

(** vs the kit's hscan over the model's handle table (pf's A26_sim.hscan_sim, returning the slot) *)
Section Sim.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Lemma hdrop_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) (cs : list (Z * Z * Z)),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.hscan OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => hdrop_scan cs (b + Z.of_N i) k kind = Some (Z.of_N slot) /\ (slot < 16)%N /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot hs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = kind
    | None => hdrop_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hdrop_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ESZ : (b + Z.of_N i) mod 16 = Z.of_N slot).
    { subst slot. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N]. rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ESZ. replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - split; [reflexivity|]. split; [exact SLT| exact EK].
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.
End Sim.
(* ---- DslSpec/ArmKitP.v 65e9d9f7 lines 31-61 ---- *)
(* ===================================================================== *)
Record mf (k : Z) (d d' : DS) : Prop := mkMf {
  mf_prog : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d;  mf_cfg : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d;  mf_op_off : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off d;  mf_fe : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d;
  mf_repeats : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats d;  mf_terse : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d;  mf_step_max : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max d;
  mf_budget : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d;  mf_steps : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d;  mf_n_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d;
  mf_n_liberr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d;  mf_n_skip : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d;  mf_saw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_saw_liberr d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_saw_liberr d;
  mf_last_rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_last_rc d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_last_rc d;  mf_n_chk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk d;  mf_n_fail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail d;
  mf_failed : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_failed d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_failed d;  mf_alloc_base : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_base d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_base d;  mf_sched32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d;
  mf_alloc_n : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + k;   (* graded like the line count: an allocating entry point ticks the schedule (ZLiftKit) *)
  mf_pc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d;
  mf_out_bytes : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 * k;
  mf_out_written : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d' <= Z.max (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d) 262144;
  mf_out : exists new, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d' = new ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d;
  mf_arena : exists new, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = new ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d;
  mf_arena_calls : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d')%N }.

Lemma mf_refl : forall k d, 0 <= k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf k d d.
Proof. intros k d Hk Hpc. constructor; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_trans : forall k1 k2 d d' d'', mf k1 d d' -> mf k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mf (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B Hk1 Hk2. destruct A, B. constructor; try congruence; try lia.
  - destruct mf_out0 as [n1 E1], mf_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mf_arena0 as [n1 E1], mf_arena1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Lemma mf_mono : forall k k' d d', mf k d d' -> k <= k' -> mf k' d d'.
Proof. intros k k' d d' A Hk. destruct A; constructor; auto; lia. Qed.

Lemma mf_arm_frame : forall k d d', mf k d d' -> 239 * k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d'.
Proof. intros k d d' A Hk. unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hk. destruct A; constructor; auto; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX; lia. Qed.
(* ---- DU/Sp/U_fr_note.v 59e5761d lines 122-127 ---- *)
Definition vnote_d (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l in
  let d1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_digest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_bytes d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + n)) (if fold then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest d) l else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest d) in
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d then d1
  else if 262144 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d + n then d1
  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_out_written d1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d1 + n)) (l :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d1).
(* ---- DU/Sp/A26_model.v f66dee94 lines 32-71 ---- *)
Definition upd_pr d (pc rng : Z) : DS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall d p r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall d p r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall d p r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_prog : forall d p r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_h : forall d p r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_pc_upd : forall d p r p', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_rng_upd : forall d p r r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_rng (upd_pr d p r) r' = upd_pr d p r'. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_same : forall d p r,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_digest d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out (upd_pr d p r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d.
Proof. intros; destruct d; repeat split; reflexivity. Qed.

(** "d' is d with the cursor moved forward inside the frame and some rng" *)
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= pc <= Z.max (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d) /\ (0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma u8D_prstep : forall d, prstep d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)).
Proof.
  intros d. unfold u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.
(* ---- DU/Sp/A26_model.v f66dee94 lines 116-127 ---- *)

(** a [prstep] is a 0-graded frame and keeps [dinv] *)
Lemma prstep_mf : forall d d', prstep d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.
(* ---- DU/Sp/U_mutD.v 621b3b21 lines 29-142 ---- *)
(* ===================================================================== *)
(** ** dsl_flag, closed                                                  *)
(* ===================================================================== *)
(** the refill (reservoir empty: one program byte becomes the 8-bit reservoir) *)
Definition flag_refill d : DS :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d =? 0 then (let '(b, d1) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits d1), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d1 (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits d1) 1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD St aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
  Lemma dsl_flag_run : forall d (st : St), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag : MDS bool) d st = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret (flagD d) st.
  Proof.
    intros d st. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag, flagD, flag_refill, u8DA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d b) = b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_bits d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

(** the simulation: gs's [flagD] vs pf's H_flag [flag_val] / [flag_vmc] *)
Lemma flag_sim : forall hp PAY CFG d c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG d c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d ->
  Z.b2z (fst (flagD d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG (snd (flagD d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf (snd (flagD d)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - (* refill *)
    pose proof (u8_simA hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - (* reservoir non-empty *)
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

(** the frame facts of a flag read: a 0-graded frame, dinv kept *)
Lemma flagD_mf : forall d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (u8D_prstep d) as PS. destruct (u8DA d) as [b d1]. cbn [fst snd] in PS |- *.
    pose proof (prstep_mf _ _ PS LE) as MF. destruct MF. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
  - cbn [fst snd]. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS. pose proof (u8D_range d) as BR || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_keep : forall d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (flagD d)).
Proof.
  intros d. unfold flagD, flag_refill. destruct (d_nbits d =? 0).
  - pose proof (proj2 (proj2 (proj2 (u8_keep d)))) as K || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd].
    assert (K1 : dkeepA d d1).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); injection EU as _ <-; [apply dkeepA_refl| destruct d; repeat split; reflexivity]. }
    eapply dkeepA_trans; [exact K1|]. destruct d1; repeat split; reflexivity.
  - cbn [fst snd]. destruct d; repeat split; reflexivity.
Qed.

Lemma flagD_keep' : forall d kf d1, flagD d = (kf, d1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d1.
Proof. intros d kf d1 E. pose proof (flagD_keep d) as K. rewrite E in K. exact K. Qed.
(* ---- DU/Sp/U_mutD.v 621b3b21 lines 151-162 ---- *)
Lemma sd_h_mf : forall d hs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma kill_frame_mf : forall d d', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.kill_frame d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf 0 d d'.
Proof.
  intros d d' [E _] LE. rewrite E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_pcfe : forall k d d', mf k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d'.
Proof. intros k d d' MF. destruct MF. lia. Qed.
Lemma sd_h_pcfe : forall d hs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d.
Proof. intros d hs. destruct d; repeat split; reflexivity. Qed.
Lemma kill_frame_pcfe : forall d d', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.kill_frame d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d.
Proof. intros d d' [E _]. rewrite E. destruct d; repeat split; reflexivity. Qed.
(* ---- DU/Sp/A26_model.v f66dee94 lines 164-189 ---- *)

(* ===================================================================== *)
(** ** A note: su's [vnote_d] is a 1-graded frame and keeps [dinv] with headroom *)
(* ===================================================================== *)
Lemma vnote_d_mf : forall fold l d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 239 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d -> mf 1 d (vnote_d fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_d_dinv : forall fold l d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 239 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (vnote_d fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(* ====================================================================== *)
(** * PART 3: the arm theorem (src/AU_A25_top.v) *)
(* ====================================================================== *)
(* the top (development header dropped; see the file header) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.   (* u8_val_range (11-15 A_endA's import) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.   (* r2 home of 11-15 H_flag's flag_val / flag_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ArmReadA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 dsl_hclear_segA_r2 acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.   (* account_funA, fl_relA, accountD_eqA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.   (* acct_vmc, acct_digest (the tail's V record) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_core.   (* norm_rc_small, fnv_fold2_acct *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_aflag.   (* flag_wf, flag_pre_next *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ShadowKitA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl.c "end kind=%s dropped=%d\n" renders (11-15 A_endA l.68-80; image-free,     copy) *)
Module PLE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PLZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.
Module ZLineEndA.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_pieces
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zconvs.
  Lemma zline_endA : forall (kind : list Z) (dropped : Z),
    zlength kind <= 16 -> -2^31 <= dropped < 2^31 ->
    renders ZF_end_kind [PA_s kind; PA_i dropped]
      (DslBytes.s "end kind=" ++ kind ++ DslBytes.s " dropped=" ++ DslBytes.sdecZ dropped ++ [10]).
  Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.
End ZLineEndA.

(** the line op_end notes (11-15 A_endA l.148-150) *)
Definition end_lineA (kf dr : bool) : list Z :=
  DslBytes.s "end kind=" ++ (if kf then DslBytes.s "def" else DslBytes.s "inf") ++ DslBytes.s " dropped="
  ++ sdecZ (if dr then 1 else 0) ++ nl.

(** the kit's scan (11-15 U_tr_N.hdrop_scan) is the walk's (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.mscan) *)
Lemma hdrop_mscan : forall k hs b i kind, length hs = 16%nat -> 0 <= b -> 0 <= i ->
  hdrop_scan hs (b + i) k kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.mscan k i b kind hs.
Proof.
  induction k as [|k IH]; intros hs b i kind L B0 I0; cbn [hdrop_scan OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.mscan]; [reflexivity|].
  pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)) as MB.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.nth_error_nth_lt hs (Z.to_nat ((b + i) mod 16)) hzero) by (rewrite L; lia).
  destruct (nth (Z.to_nat ((b + i) mod 16)) hs hzero) as [[k0 p0] n0]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.hkd. cbn [fst].
  destruct (k0 =? kind); [reflexivity|]. replace (b + i + 1) with (b + (i + 1)) by lia. apply IH; lia.
Qed.
Lemma hdrop_mscan0 : forall k hs b kind, length hs = 16%nat -> 0 <= b ->
  hdrop_scan hs b k kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.mscan k 0 b kind hs.
Proof.
  intros k hs b kind L B0. rewrite <- (hdrop_mscan k hs b 0 kind L B0 ltac:(lia)). rewrite Z.add_0_r. reflexivity.
Qed.

Section Arm25A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the arm-family equation (11-15 A_endA l.98) *)
  Hypothesis Z25 : zstepD 25%N = ZArmsGen.op_end (amallocD RESV) afreeD psa_so set_so_psa.
  (** the librep / hp laws (11-15 A_endA l.100-107, 120-126) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  (** the ASan layer's laws, ONE site (                    SFREE, FFL, GS_FRAME, ACI_FILE / BUF / RSEG / BUFH / DSLC / ERRNO /
      AUXV / SSP; the two RELRO cell laws of the        list are not used by arm 25,                   ) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the destructors at op_end's models (11-15 A_endA l.133-138) *)
  Hypothesis KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END
      (zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Hypothesis KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END
      (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  (** the AU sites arm 25 calls that are not proved (11-15 A_endA l.169 NSITE; the hclear site,                   ) *)
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis HCLR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt.
  (**      the budget fields kept at 25 (ArmBudA.arm_stmtAxB_of0) *)
  Hypothesis BK25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  Hypothesis BKK25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.

  (** arm 25's two calls of the note site (11-15 A_endA l.171-217): the format AU25_FMT (.str.71), a2 = "def" / "inf"
      (AU25_STR_DEF / AU25_STR_INF, au25_str), a3 = dropped; at the arm's own context F (AU: no dsl_step frame) *)
  Lemma NOTE25 : forall (F : actxA) RNG (d : DS) s m c (kf dr : bool) (ret sp : Z)
      (x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A <= sp -> 0 <= sp <= 2^64 ->
    sp <= ac_sp F -> sp mod 16 = 0 ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote psa_so set_so_psa (end_lineA kf dr) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA librep hp AI glob_shzA
                                 F d c (end_lineA kf dr) m sp (wz ret) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz ret) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F))
            (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_FMT) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_str (Z.b2z kf))) (wz (Z.b2z dr))
            x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.A_DSL_NOTE) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c kf dr ret sp x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK FP MC SF0 SF3 SPL SP0 SPH S16 OB FRM.
    eapply (NSITE F RNG d s m c PLZ.ZF_end_kind (end_lineA kf dr)
              [PLE.PA_s (if kf then DslBytes.s "def" else DslBytes.s "inf"); PLE.PA_i (if dr then 1 else 0)]
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_FMT sp [] (wz ret) x5 x6 x7 x8 x9
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_str (Z.b2z kf))) (wz (Z.b2z dr))
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc);
      [ exact AOK | exact FP | exact MC | exact SF0 | exact SF3 | exact SPL
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia | exact S16
      | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
      | vm_compute; reflexivity
      | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app];
        split; [| split; [| exact I]]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA];
        [destruct kf; vm_compute; reflexivity| destruct dr; split; [lia| vm_compute; reflexivity| lia| vm_compute; reflexivity]]
      | unfold end_lineA, nl; apply ZLineEndA.zline_endA; [destruct kf; vm_compute; intros HC; discriminate HC| destruct dr; lia]
      | destruct kf, dr; vm_compute; reflexivity
      | destruct kf, dr; vm_compute; split; intros HC; discriminate HC
      | unfold end_lineA, nl;
        repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]
                     | (destruct kf; apply bytes_ok_s)]
      | exact OB | exact FRM ].
  Qed.

  (* ====================================================================== *)
  (** ** arm-level helpers (AU inlined arm; no 11-15 twin: 11-15's arm ran in dsl_step's frame).
      A step that keeps the client addresses outside V (presFA F (winVA F)) keeps target_run's slots and scratch; a step
      writing only V and the stack window closes MemInvAc (closeVS); the accounting tail's continuation gives arm_postA
      (EXIT25). *)
  (* ====================================================================== *)
  Lemma bytes_at_presF : forall F W (m m' : mem) A bs, presFA AI F W m m' -> Mem.bytes_at psegs m A bs ->
    (forall a, A <= a < A + Z.of_nat (length bs) -> aclientA AI F W a) -> Mem.bytes_at psegs m' A bs.
  Proof.
    intros F W m m' A bs PR (H0 & H1 & HB) CL. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    rewrite <- (HB i Hi). unfold Mem.mrd.
    rewrite (proj1 (PR (A + Z.of_nat i) ltac:(lia) (CL (A + Z.of_nat i) ltac:(lia)))). reflexivity.
  Qed.

  Lemma wr_at_presF : forall F W (m m' : mem) A n, presFA AI F W m m' -> Mem.wr_at psegs m A n ->
    (forall a, A <= a < A + n -> aclientA AI F W a) -> Mem.wr_at psegs m' A n.
  Proof.
    intros F W m m' A n PR (H0 & H1 & HW) CL. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    apply (proj2 (PR (A + i) ltac:(lia) (CL (A + i) ltac:(lia)))). apply HW. exact Hi.
  Qed.

  Lemma rw_cells_presF : forall F W (m m' : mem) A cs, presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> aclientA AI F W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs PR RC CL. pose proof RC as [[Hwf (H0 & H1 & _)] _].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as CLn. rewrite CLn in H1.
    eapply A_hsiteA.rw_cells_agreeA; [exact RC|]. intros a Ha. exact (proj1 (PR a ltac:(lia) (CL a Ha))).
  Qed.

  Lemma shz0_presF : forall F W (m m' : mem) P len, presFA AI F W m m' -> shz0 psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a) -> shz0 psegs m' P len.
  Proof.
    intros F W m m' P len PR H CL. unfold shz0, u8ro in *. eapply bytes_at_presF; [exact PR| exact H|].
    rewrite repeat_length. exact CL.
  Qed.

  Lemma shw_presF : forall F W (m m' : mem) P len, presFA AI F W m m' -> ShadowWrA.shw psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a) -> ShadowWrA.shw psegs m' P len.
  Proof. intros F W m m' P len PR H CL. unfold ShadowWrA.shw in *. eapply wr_at_presF; [exact PR| exact H| exact CL]. Qed.

  (** the shadow of an 8-aligned client range is client (aclientA's last clause) *)
  Lemma client_shA : forall F W P len a, 0 <= P -> P mod 8 = 0 -> 0 < len ->
    (forall a', P <= a' < P + len -> ((ac_sp F <= a' < 2^47)
        \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                      < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) /\ ~ W a') ->
    shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a.
  Proof.
    intros F W P len a P0 P8 L0 H Ha. rewrite A_minvA.nshz_val in Ha by lia.
    assert (EQ : forall k, 0 <= k -> shadow_of (P + 8 * k) = shadow_of P + k)
      by (intros k Hk; unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; lia).
    assert (B : P + 8 * (a - shadow_of P) < P + len) by (clear - Ha P8 P0 L0; Z.div_mod_to_equations; lia).
    destruct (H (P + 8 * (a - shadow_of P)) ltac:(lia)) as [HC NW].
    unfold aclientA. right; right; right; right. exists (P + 8 * (a - shadow_of P)). split; [exact HC|]. split; [exact NW|].
    rewrite EQ by lia. lia.
  Qed.

  (** target_run's slots (at s1 = sp, above V) across a step that keeps the client addresses outside V *)
  Lemma pslotsA_presF : forall F (m m' : mem), 0 <= ac_sp F -> ac_sp F <= ac_s1 F -> ac_s1 F + 536 <= 2^47 ->
    V_A F + A_V_SIZE <= ac_sp F -> presFA AI F (winVA F) m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' L0 L1 L2 L3 PR (sl & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    assert (CL : forall a, ac_s1 F <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    exists sl. split; [exact SC|]. unfold slots_cellsA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_presF; [exact PR| eassumption|]); intros a Ha; apply CL;
      rewrite ?Z1, ?Z2, ?Z3, ?Z4 in Ha; lia.
  Qed.

  (** target_run's scratch (r4: with the runs' shadow) across a step that keeps the client addresses outside V *)
  Lemma pscratchA_presF : forall F (m m' : mem), actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' AS S1 L2 PR ((j1 & C1) & (j2 & C2) & (j3 & C3) & (j4 & C4) & (j5 & C5) & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof AS as (A32 & ALO & ALS & _ & _ & FR32 & _ & _ & _ & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & _ & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (F0 : 0 <= ac_fr F) by lia.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    assert (SS0 : 0 <= ac_s1 F) by (unfold ARM_STACK_A in *; lia).
    assert (S8 : forall k, k mod 8 = 0 -> (ac_s1 F + k) mod 8 = 0)
      by (intros k Hk; rewrite S1; clear - A32 Hk; Z.div_mod_to_equations; lia).
    assert (CL1 : forall a, ac_s1 F + 112 <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    assert (INB : forall a', ac_fr F + 32 <= a' < ac_fr F + 480 -> exists b, In b (ac_fk F)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                     < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).
    { intros a' Ha'. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia. }
    assert (CLL : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> aclientA AI F (winVA F) a).
    { intros a Ha. unfold aclientA. right; right; left. destruct (INB a Ha) as (b & Hb & Hr). exists b.
      split; [exact Hb|]. split; [exact Hr| unfold winVA, V_A, A_V_OFF; lia]. }
    assert (CLS : forall k len, k mod 8 = 0 -> 112 <= k -> k + len <= 536 -> 0 < len ->
       forall a, shadow_of (ac_s1 F + k) <= a < shadow_of (ac_s1 F + k) + Z.of_nat (nshz (ac_s1 F + k) len) -> aclientA AI F (winVA F) a).
    { intros k len K8 K1 K2 K3 a Ha. eapply (client_shA F (winVA F) (ac_s1 F + k) len a); [lia| apply S8; exact K8| exact K3| | exact Ha].
      intros a' Ha'. split; [left; lia| unfold winVA; lia]. }
    assert (FB' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (shadow_of (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells).
    { eapply rw_cells_presF; [exact PR| exact FB|]. intros a Ha.
      assert (FBS : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56)
        by (vm_compute; reflexivity).
      rewrite FBS in Ha.
      assert (SH4 : shadow_of (ac_fr F + 32) = shadow_of (ac_fr F) + 4).
      { replace (ac_fr F + 32) with (ac_fr F + 8 * 4) by lia. unfold shadow_of.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by (clear - FR32 F0; Z.div_mod_to_equations; lia). lia. }
      assert (NS : Z.of_nat (nshz (ac_fr F + 32) 448) = 56)
        by (rewrite A_minvA.nshz_val by lia; clear - FR32 F0; Z.div_mod_to_equations; lia).
      eapply (client_shA F (winVA F) (ac_fr F + 32) 448 a); [lia| clear - FR32 F0; Z.div_mod_to_equations; lia| lia| | rewrite SH4, NS; lia].
      intros a' Ha'. split; [right; exact (INB a' ltac:(lia))| unfold winVA, V_A, A_V_OFF; lia]. }
    unfold pscratchA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [exists j1; eapply rw_cells_presF; [exact PR| exact C1|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j2; eapply rw_cells_presF; [exact PR| exact C2|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j3; eapply rw_cells_presF; [exact PR| exact C3|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j4; eapply rw_cells_presF; [exact PR| exact C4|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j5; eapply rw_cells_presF; [exact PR| exact C5|]; intros a Ha; apply CLL;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exact FB'|].
    split; [eapply shz0_presF; [exact PR| exact Z1| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W1| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z2| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W2| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z3| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W3| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z4| apply CLS; first [reflexivity| lia]]|].
    eapply shw_presF; [exact PR| exact W4| apply CLS; first [reflexivity| lia]].
  Qed.

  (** a write window of the stack below sp (above the run's floor page) and V. A Local Notation, not a Definition:
      the one VSw Definition lives in ArmTopKitA v2 (         ); the body is word for word the kit's (                  ) *)
  Local Notation VSw F := (fun iv : Z * Z =>
    (ac_lo F + 4096 <= fst iv /\ snd iv <= ac_sp F) \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)).

  Lemma dj_VS : forall F W A n, Forall (VSw F) W ->
    (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) -> (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A n.
  Proof.
    intros F W A n HW H1 H2. induction HW as [|[l h] W' X _ IH]; cbn [disjoint_from]; [exact I|].
    split; [cbn [fst snd] in X; lia| exact IH].
  Qed.

  Lemma VS_warm : forall F W, Forall (VSw F) W -> A_minvA.warmA F W [].
  Proof. intros F W HW. eapply Forall_impl; [| exact HW]. intros iv [X|X]; [left| right; right; left]; exact X. Qed.

  (** MemInvAc after a step that wrote only V and the stack window (A_minvA.minvc_close_armA, its frame facts here) *)
  Lemma closeVS : forall F RNG (d d' : DS) s (m m' : mem) W (c c' : vmc) LA LBL errv,
    A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> Forall (VSw F) W ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s m' c'.
  Proof.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AS MU WM HW MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof LAWS as [_ _ GSF ACIF ACIB _ _ _ _ _ _ _ _].
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
    assert (IMG : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n).
    { intros A n H. apply (dj_VS F); [exact HW| left| left]; unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
    assert (SHI : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= 17594333495296
                  /\ 2147450880 <= shadow_of (ac_sp F - ARM_STACK_A)).
    { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
      clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
    assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
    { apply (dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia|].
      destruct FK as [[K1 K2]|[K1 K2]]; [right| left]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (SO' : StdioFilesA.stdout_file m' (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| apply IMG| apply IMG];
        apply Z.leb_le; vm_compute; reflexivity. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteA.scratch_okA_munchA W m m' d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply IMG; apply Z.leb_le; vm_compute; reflexivity.
      intros [[p A0] k] Hb.
      assert (HbL : In (p, A0, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BK & BS & BT).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply (dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia| unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
    assert (SZ' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, shz0, u8ro in *.
      eapply Frame.bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length. exact DSH. }
    eapply (A_minvA.minvc_close_armA librep hp AI glob_shzA LR_FRAMEc LR_VM GSF ACIF ACIB F RNG d d' s s m m' W [] c c' LA LBL errv
              MO AS MU WM (VS_warm F W HW));
      first [ exact MI' | exact ST' | exact SO' | exact SZ' | exact SCR' | exact V' | exact REL' | exact WF'
            | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN
            | reflexivity | intros iv [] ].
  Qed.

  (** the accounting block keeps what the invariant's frame reads *)
  Lemma account_keepA : forall (d : DS) opn r, let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA opn r d in
    d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
    /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d.
  Proof.
    intros d opn r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA. cbv zeta.
    destruct (norm_rc r =? DSL_OK); [| destruct (norm_rc r =? DSL_LIBERR)]; destruct d; cbn; repeat split; reflexivity.
  Qed.

  (** the join: the accounting tail's continuation (acct_tailK_r2.tailKA) gives the arm's post. The arm's own steps keep
      the client addresses outside V from the entry memory m0 on (PR04), so the slots and the scratch come from m0 *)
  Lemma EXIT25 : forall (F : actxA) RNG RNG4 (d d4 : DS) s4 (m0 m4 : mem) c4 (rcv : Z)
      (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    AFpZone.fpk (ac_L F) RNG RNG4 ->
    MemInvAc librep hp AI glob_shzA F RNG4 d4 s4 m4 c4 -> pslotsA F m0 -> pscratchA F m0 ->
    presFA AI F (winVA F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 25) rcv d4) s4
                    (fun r1 s1 R1 ms1 => AFpZone.fpk (ac_L F) RNG R1 /\ arm_postA librep hp AI glob_shzA F 25 d m0 gp tp s0 r1 s1 R1 ms1) ms')
      F RNG4 c4 FR fc m4 (Z.of_N 25) rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6.
  Proof.
    intros F RNG RNG4 d d4 s4 m0 m4 c4 rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc
           AOK S1SP SLT FRM RCB NOK NLE NSK FK4 MC4 PSL0 PSC0 PR04 DI4 AF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
    intros m5 y10 y11 y12 V5 MU5 WM5 MI5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (A_hsiteA.implMDA_run RNG4 _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 25) rcv d0)));
      [intros st0; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    split; [exact FK4|].
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG4 d4 s4 m4 c4) MC4) as (LA & LBL & errv & MO).
    pose proof MO as (V4 & REL4 & WF4 & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    set (c5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c4 (Z.of_N 25) rcv) in *.
    set (d5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 25) rcv d4).
    assert (HW : Forall (VSw F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA.
      constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|]. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)).
    { eapply Frame.stk_transport_disjoint; [exact ST4| exact MU5| exact WM5|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA. cbn [disjoint_from].
      unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; try lia. }
    pose proof (account_keepA d4 (Z.of_N 25) rcv) as (EA & EH & ET & EB & EP & EC & ES & EN). fold d5 in EA, EH, ET, EB, EP, EC, ES, EN.
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5).
    { unfold c5, d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; cbn [orb Z.eqb]; vm_rel_from REL4. }
    assert (WF5 : vm_wf d5).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest_range (d_digest d4) (Z.of_N 25) rcv) as DR0.
      unfold d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      pose proof (af_n_ok _ _ AF) as AN1. pose proof (af_n_liberr _ _ AF) as AN2. pose proof (af_n_skip _ _ AF) as AN3.
      pose proof (af_budget _ _ AF) as AB0.
      destruct WF4; destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; constructor; dvcbn;
        try assumption; try lia. }
    assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG4 d5 s4 m5 c5).
    { eapply (closeVS F RNG4 d4 d5 s4 m4 m5 _ c4 c5 LA LBL errv MO AS MU5 WM5 HW MI5 ST5 V5 REL5 WF5);
        first [reflexivity| assumption]. }
    assert (PR45 : presFA AI F (winVA F) m4 m5).
    { apply (A_minvA.presF_armA AI F RNG4 s4 LA LBL m4 m5 _ [] HP4 AS MU5 WM5 (VS_warm F _ HW)). intros iv []. }
    assert (PR05 : presFA AI F (winVA F) m0 m5) by (eapply (ASpPres.presFA_trans AI); [exact PR04| exact PR45]).
    unfold arm_postA. cbv beta iota.
    exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (wz rcv), (wz (Z.of_N 25)), s9, t3, t4, t5, t6, FR, fc, m5.
    split; [reflexivity|]. split; [exact FRM|].
    split; [exists c5; exact MC5|].
    split; [eapply (pslotsA_presF F m0 m5); [unfold ARM_STACK_A in *; lia| lia| exact SLT| exact VT| exact PR05| exact PSL0]|].
    split; [eapply (pscratchA_presF F m0 m5); [exact AS| exact S1SP| exact SLT| exact PR05| exact PSC0]|].
    split; [eapply (ASpPres.presFA_weaken AI F (winVA F) (winArmA F) m0 m5 PR05); intros a Ha; left; exact Ha|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.fl_relA. exists rcv, d4.
    split; [exact RCB|]. split; [exact DI4|]. split; [exact AF| reflexivity].
  Qed.

  (** at an arm's entry (sp = ac_sp F, V = V_A F, P = to_bytes (d_prog d)): the premises the AU byte-read sites
      (Sites.dsl_u8_specA_r2 / dsl_flag_specA_r2) take, from arm_stmtA's actx_okA / fpA and the opened invariant *)
  Lemma entry_sitesA : forall F RNG (d : DS) s (m : mem) c,
    actx_okA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> 0 < Z.of_nat (length (d_prog d)) ->
    let P := to_bytes (d_prog d) in
    VAT psegs m (V_A F) c /\ u8ro psegs m (mv_prog c) P /\ Mem.mem_inv psegs m /\ u8_pre (V_A F) c P /\ flag_ok c
    /\ stk psegs m (ac_lo F) (ac_sp F) /\ ac_lo F + 4096 <= ac_sp F /\ ATOP <= ac_lo F /\ V_A F + VSIZE <= ac_lo F
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ 0 < mv_prog_len c
    /\ shbase_ok psegs m /\ shz0 psegs m (V_A F) VSIZE /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAU.img_hi <= V_A F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V_A F) VSIZE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK FP MC PLP P.
    pose proof (actx_okA_site F AOK) as ASITE.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _ & _ & MI & STK & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL.
    pose proof FP as (FSTK & _ & FIMG & _ & _ & FV & FVS & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c ASITE MC PLP)
      as (WFC & PRE & PB1 & SHB1 & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PL1).
    pose proof REL as (E1 & E2 & _).
    assert (FOK : flag_ok c).
    { unfold flag_ok. pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      rewrite EB, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (A_minvA.LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply A_minvA.In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    split; [exact V|]. split; [exact PB1|]. split; [exact MI|]. split; [exact PRE|]. split; [exact FOK|]. split; [exact STK|].
    split; [unfold ARM_STACK_A in *; lia|]. split; [lia|].
    split; [unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia|].
    split; [rewrite E1, E2; lia|]. split; [exact PL1|].
    split; [exact SHB1|]. split; [exact SZV1|]. split; [exact SZP1|]. split; [exact RV1|]. split; [exact RP1|]. split; [exact VIM1|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [exact FIMG|]. split; [exact FV|]. split; [exact FVS|].
    split; rewrite E1, E2; apply RPG; lia.
  Qed.

  (** the statement's shape, for the work ahead *)
  Definition ARM25_GOAL : Prop := arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 25%N.

  (* DEVELOPMENT: the opening of end_A; the compile log shows the goal at Show *)
  Theorem end_A : ARM25_GOAL.
  Proof.
    unfold ARM25_GOAL, arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof MC as MC0.
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    destruct ROOM as [ROOM PLP]. pose proof ROOM as (RM1 & RM2 & RM3).
    (* ---- split off the accounting (r2: the inlined arm's model is dtD_step >>= accountD) ---- *)
    apply implMDA_bindD_cps.
    (* ---- the model: op_end's flag (11-15 A_endA l.235-246) ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 25%N d) with (zstepD 25%N d).
    rewrite Z25. unfold ZArmsGen.op_end.
    apply (implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (KFV & REL1 & WF1 & K1).
    destruct (flagD d) as [kf d1] eqn:EFL. cbn [fst snd] in KFV, REL1, WF1, K1 |- *.
    pose proof (flagD_mf d RM1) as MF1. pose proof (flagD_dinv d DI) as DI1. rewrite EFL in MF1, DI1. cbn [snd] in MF1, DI1.
    set (P := to_bytes (d_prog d)) in *. set (c1 := flag_vmc c P) in *.
    set (kind := if kf then K_DEF else K_INF) in *.
    assert (KR : 0 <= kind < 2^31) by (subst kind; destruct kf; unfold K_DEF, K_INF; lia).
    (* ---- dropped <- dsl_hdrop: the choice byte, then the scan over the handles (11-15 A_endA l.247-262) ---- *)
    apply implMDA_bindD_cps. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. change (N.to_nat 16) with 16%nat.
    apply (implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 16) (choiceDA 16)); [intros st0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (UB2 & REL2 & WF2 & K2).
    pose proof (u8D_prstep d1) as PS2. pose proof (mf_pcfe _ _ _ MF1) as PC1.
    pose proof (prstep_dinv _ _ PS2 PC1 DI1) as DI2. pose proof (prstep_mf _ _ PS2 PC1) as MF2.
    unfold choiceDA. destruct (u8DA d1) as [b d2] eqn:EU2. cbn [fst snd N.eqb] in UB2, REL2, WF2, K2, DI2, MF2, PS2 |- *.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    assert (MF02 : mf 0 d d2) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1| exact MF2| lia| lia]).
    pose proof (mf_pcfe _ _ _ MF02) as PC2.
    assert (K02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d2)
      by (eapply dkeepA_trans; [exact (flagD_keep' _ _ _ EFL)| exact K2]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_getD.
    pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR2 & _).
    pose proof (u8_val_range c1 (to_bytes (d_prog d1))) as BR. rewrite <- UB2 in BR.
    pose proof (hdrop_sim hp 16 0 b kind (d_h d2) (mv_h c2) HSR2 (vw_h_len _ WF2) ltac:(lia)) as SIM.
    rewrite Z.add_0_r in SIM.
    (* ==== the machine: from the op-table target (AU: dsl_step inlined, no entry kit) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA.
    replace (A_ARM_ENTRY 25) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_ENTRY by (vm_compute; reflexivity).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_head.
    (* ---- the facts dsl_flag reads (11-15 A_endA l.303-323, at the arm's own context F and memory m) ---- *)
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c ASITE MC PLP)
      as (WFC & PRE & PB1 & SHB1' & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PL1).
    assert (FOK : flag_ok c).
    { unfold flag_ok. pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      rewrite EB, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ==== dsl_flag (the placed AU site's proof, its callee dsl_u8 by its proof) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
                RNG (ac_sp F) (V_A F) c P (ac_lo F) m FR fc);
        [ exact V | exact PB1 | exact MI | exact PRE | exact FOK | exact STK | unfold ARM_STACK_A in *; lia | lia
        | right; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *; lia
        | rewrite E1, E2; unfold zlength in *; lia
        | exact PL1 | exact SHB1' | exact SZV1 | exact SZP1 | exact RV1 | exact RP1 | exact VIM1
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; unfold zlength in *; lia
        | rewrite E1, E2; apply RPG; unfold zlength in *; lia ]. }
    intros ms1 PO1.
    destruct PO1 as (z1 & z5 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1f & ST1 & SHB1 & SZV1f & SZP1f).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_FLAG)) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_FLAG)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (FV01 : flag_val c P = 0 \/ flag_val c P = 1) by (rewrite <- KFV; destruct kf; cbn; lia).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_kind _ RNG (flag_val c P)); [exact FV01|].
    fold c1 in V1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_aflag.flag_pre_next _ _ _ PRE) as PRE1. fold c1 in PRE1.
    (* ==== dsl_u8 (the choice byte) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
                RNG (ac_sp F) (V_A F) c1 P (ac_lo F) m1 FR fc);
        [ exact V1 | exact PB1f | exact MI1 | exact PRE1 | exact ST1 | unfold ARM_STACK_A in *; lia | lia
        | right; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *; lia
        | change (mv_prog c1) with (mv_prog c); change (mv_prog_len c1) with (mv_prog_len c); rewrite E1, E2; unfold zlength in *; lia
        | exact PL1 | exact SHB1 | exact SZV1f | exact SZP1f | exact RV1 | exact RP1 | exact VIM1
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | change (mv_prog c1) with (mv_prog c); change (mv_prog_len c1) with (mv_prog_len c); rewrite E1, E2; apply RPG; unfold zlength in *; lia
        | change (mv_prog c1) with (mv_prog c); change (mv_prog_len c1) with (mv_prog_len c); rewrite E1, E2; apply RPG; unfold zlength in *; lia ]. }
    intros ms2 PO2.
    destruct PO2 as (w1 & w11 & w12 & w13 & w14 & w15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_U8)) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_U8)
      by (apply bv_eq; vm_compute; reflexivity).
    fold c2 in V2.
    assert (UB2' : b = u8_val c1 P).
    { rewrite UB2. unfold P. pose proof K1 as KK. unfold AKitDefs.dkeepA in KK. destruct KK as (K1P & _). rewrite K1P. reflexivity. }
    rewrite <- UB2'.
    (* ==== the invariant at the scan: the two sites wrote V's pc / bits words and the stack below sp ==== *)
    set (W12 := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F); (V_A F + 16, V_A F + 24);
                 (ac_sp F - 16, ac_sp F)]).
    assert (HW12 : Forall (VSw F) W12).
    { unfold W12. unfold ARM_STACK_A, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MU12 : munch W12 m m2).
    { eapply Frame.munch_trans; [eapply Frame.munch_weaken; [| exact MU1]| eapply Frame.munch_weaken; [| exact MU2]];
        intros x Hx; unfold W12 in Hx; cbn [outside] in Hx |- *; clear - Hx; tauto. }
    assert (WM12 : wmono psegs m m2) by (eapply Frame.wmono_trans; eassumption).
    assert (MC2 : MemInvAc librep hp AI glob_shzA F RNG d2 s m2 c2).
    { pose proof K02 as KK. unfold AKitDefs.dkeepA in KK.
      repeat match type of KK with _ /\ _ => let X := fresh "KE" in destruct KK as [X KK] end.
      eapply (closeVS F RNG d d2 s m m2 W12 c c2 LA LBL errv MO0 ASITE MU12 WM12 HW12 MI2 ST2 V2 REL2 WF2);
        first [reflexivity| assumption]. }
    assert (PR02 : presFA AI F (winVA F) m m2).
    { apply (A_minvA.presF_armA AI F RNG s LA LBL m m2 W12 [] HP ASITE MU12 WM12 (VS_warm F _ HW12)). intros iv []. }
    (* ==== the scan (the walk's au25_scan / au25_loop over V.h) ==== *)
    assert (WFC2 : vmc_wf c2).
    { unfold c2, c1. apply U_u8.u8_wf; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_aflag.flag_wf;
        [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X]|].
      destruct PRE1 as (_ & _ & _ & _ & _ & X & _). exact X. }
    pose proof (wf_h_len _ WFC2) as HL16.
    pose proof (proj1 (VAT_hsplit psegs m2 (V_A F) c2 HL16) V2) as (_ & HC2 & _).
    pose proof (wf_h _ WFC2) as HWF2.
    assert (EKD : kind = 4 - flag_val c P) by (rewrite <- KFV; subst kind; destruct kf; reflexivity).
    rewrite (hdrop_mscan0 16 (mv_h c2) b kind HL16 ltac:(lia)) in SIM.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_scan _ RNG (flag_val c P) b (V_A F + 192) (mv_h c2) m2 FR fc);
      [ exact FV01 | exact BR | unfold A_V_SIZE in *; lia | unfold A_V_SIZE in *; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FV| lia| unfold A_V_SIZE; lia]
      | exact HC2 | exact HL16 | exact HWF2 | | ].
    - (* ===== not found: the note "end kind=.. dropped=0", the tail with rc 2 (DSL_SKIP), the join ===== *)
      intros y14 NF.
      rewrite <- EKD in NF.
      destruct (hscan Lz 16 0 (Z.to_N b mod 16) kind (d_h d2)) as [slot|] eqn:EHS;
        [destruct SIM as (SIM & _); rewrite NF in SIM; discriminate SIM|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply A_hsiteA.implMDA_bindD_cps.
      rewrite <- KFV.
      replace (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU_DSL_NOTE) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.A_DSL_NOTE)
        by (apply bv_eq; vm_compute; reflexivity).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { change (wz 0) with (wz (Z.b2z false)).
        eapply (NOTE25 F RNG d2 s m2 c2 kf false OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE0 (ac_sp F));
          [ exact ASITE | exact FP | exact MC2 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | unfold ARM_STACK_A in *; lia | lia | clear - A32; Z.div_mod_to_equations; lia
          | destruct MF02; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia | exact FRM ]. }
      cbv beta. intros [[] d3] st3 RNG3 ms3 (FK3 & PO3).
      destruct PO3 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR3 & fc3 & m3 & -> & FRM3 & Ed3 & MC3
                       & PR23 & MU3 & WM3 & KP3).
      cbn [snd] in Ed3, MC3 |- *. subst d3.
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE0)) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE0)
        by (apply bv_eq; vm_compute; reflexivity).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_tail2.
      replace (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
        by (apply bv_eq; vm_compute; reflexivity).
      set (d3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (end_lineA kf false) d2) in *.
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c2 (end_lineA kf false)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c2 (zlength (end_lineA kf false)))) in *.
      assert (LL : zlength (end_lineA kf false) <= 239) by (unfold end_lineA; destruct kf; vm_compute; intros HH; discriminate HH).
      assert (MF23 : mf 1 d2 (vnote_d true (end_lineA kf false) d2)) by (apply vnote_d_mf; [exact LL| exact PC2]).
      change (vnote_d true (end_lineA kf false) d2) with d3 in MF23.
      assert (MF03 : mf (0 + 1) d d3) by (eapply mf_trans; [exact MF02| exact MF23| lia| lia]).
      assert (DI3 : dinv d3).
      { change d3 with (vnote_d true (end_lineA kf false) d2). apply vnote_d_dinv; [exact LL| | exact DI2].
        destruct MF02; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia. }
      assert (PLP3 : 0 < Z.of_nat (length (d_prog d3))) by (rewrite (mf_prog _ _ _ MF03); exact PLP).
      pose proof (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG3 d3 st3 m3 c3) MC3) as (LA3 & LBL3 & errv3 & MO3).
      pose proof MO3 as (V3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG3 d3 st3 m3 c3 ASITE MC3 PLP3)
        as (WFC3 & _).
      assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI); [exact PR02| exact PR23]).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_generic _ F RNG3 c3 FR3 fc3 WFC3 m3 (Z.of_N 25) 2);
        [ lia | lia | | exact V3 | exact MI3 | ].
      + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [fpAk FK3; exact FP|].
        eapply (pslotsA_presF F m m3); [clear - ALO ALS AL; unfold ARM_STACK_A in *; lia| lia| exact SLT47| | exact PR03| exact PSL].
        clear - VSZ VBB ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia.
      + eapply (EXIT25 F RNG RNG3 d d3 st3 m m3 c3 2); [exact AOK| exact S1SP| exact SLT47| exact FRM3| lia| exact NOK| exact NLE| exact NSK
          | exact FK3| exact MC3| exact PSL| exact PSC| exact PR03| exact DI3| eapply (mf_arm_frame 1); [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]].
    - (* ===== found: dsl_hclear (the slot cleared, then the destructor), the note "dropped=1", the tail with rc 0 (DSL_OK) ===== *)
      intros slotZ y12 y13 y14 FD.
      rewrite <- EKD in FD.
      destruct (hscan Lz 16 0 (Z.to_N b mod 16) kind (d_h d2)) as [slot|] eqn:EHS; [| rewrite FD in SIM; discriminate SIM].
      destruct SIM as (SIM & SLT16 & HK). rewrite FD in SIM. injection SIM as ESL. subst slotZ.
      rewrite <- (hdrop_mscan0 16 (mv_h c2) b kind HL16 ltac:(lia)) in FD.
      pose proof (hdrop_scan_some _ _ _ _ _ FD) as (SR & p0 & n0 & NTH).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* the model: dsl_hclear slot (the slot cleared, then the destructor) ;;; ret true *)
      apply A_hsiteA.implMDA_bindD_cps.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
      apply (A_hsiteA.implMDA_run_bind RNG _ (fun dd : DS => (nthN slot (d_h dd) h_empty, dd))); [intros st0; reflexivity|].
      cbn [fst snd].
      set (e := nthN slot (d_h d2) h_empty) in *.
      rewrite HK. replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; clear - KR; subst kind; destruct kf; cbv; discriminate).
      apply A_hsiteA.implMDA_modify_bind.
      change (sd_h d2 (set_nthN slot (d_h d2) h_empty)) with (hclr slot d2).
      assert (INe : In e (d_h d)).
      { subst e. destruct K02 as (_ & _ & _ & E2H & _). rewrite <- E2H, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF2). lia. }
      pose proof (LR_KINDS m d (pws c) LA LBL e LR INe) as (KD & KI & _). rewrite HK in KD, KI.
      (* the machine: dsl_hclear (the placed AU site statement HCLR) *)
      apply A_zallocA.implMDA_prefix.
      replace (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU_DSL_HCLEAR) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DSL_HCLEAR)
        by (apply bv_eq; vm_compute; reflexivity).
      destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d2 s m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (_ & _ & _ & _ & SCR2 & HP2 & _ & _ & SO2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT2 & SZ2 & _ & _ & _ & VH2 & _).
      match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ (fun ms' => ImplA.implMDA _ _ _ ?Q ms') _ => set (QK := Q) end.
      (* ---- both destructor exits: the kill contract, the dropped = 1 note, the tail with rc 0, the join ---- *)
      assert (KN : forall (entry : Z) (act : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (unit * DS)) (m3 : mem)
                     (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
          kill_stmtA librep hp AI glob_shzA entry act p0 F slot d2 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclr_mem (V_A F) (Z.of_N slot) (ac_sp F) (ac_lo F) c2 m2 m3 ->
          ImplA.implMDA RNG (act (hclr slot d2)) s QK
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
               (mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_HCLEAR) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) v5 v6 v7 s0 (wz (ac_s1 F)) (wz p0)
                  v11 v12 v13 v14 v15 v16 v17 (wz (flag_val c P)) (wz (4 - flag_val c P)) (wz (V_A F + 192)) (wz (ac_fr F + 160))
                  (wz (Z.of_N 25)) (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) v28 v29 v30 v31)
               FR (wz entry) fc None m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))).
      { intros entry act m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 KSt HM.
        destruct HM as (V3 & MU3 & WM3 & MI3 & ST3 & SZ3).
        set (cK := set_h c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list (mv_h c2) (Z.to_nat (Z.of_N slot)))) in *.
        set (W3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * Z.of_N slot) (ac_sp F)) in MU3.
        assert (VHO : VH_OFF = 192) by reflexivity.
        assert (SHS : 2147450880 <= shadow_of (ac_sp F - 4128)
                      /\ shadow_of (ac_sp F - 4128) + Z.of_nat (nshz (ac_sp F - 4128) 4096) <= 17594333495296
                      /\ shadow_of (ac_lo F + 4096) <= shadow_of (ac_sp F - 4128)
                      /\ shadow_of (ac_sp F - 4128) + Z.of_nat (nshz (ac_sp F - 4128) 4096) <= shadow_of (ac_sp F)).
        { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite !A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
          clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
        assert (WA3 : A_minvA.warmA F W3 []).
        { destruct SHS as (_ & _ & SH3 & SH4). unfold W3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws. rewrite VHO.
          apply A_minvA.warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
          apply A_minvA.warmA_cons_stk; [clear - ALS; unfold ARM_STACK_A in *; lia| lia|].
          apply A_minvA.warmA_cons_stksh; [exact SH3| exact SH4| apply A_minvA.warmA_nil]. }
        assert (DJ3 : forall A n, 0 <= n -> A + n <= AddrAU.img_hi -> disjoint_from W3 A n).
        { intros A n H0 H1. destruct SHS as (SH1 & _). unfold W3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws.
          cbn [disjoint_from]. rewrite VHO.
          clear - H0 H1 SH1 VIM1 ALO ALS AL VBB VSZ. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; lia. }
        assert (SO3 : StdioFilesA.stdout_file m3 (psa_so s)).
        { eapply (A_hsiteA.stdout_file_munchA W3 m2 m3); [exact SO2| exact MU3| exact WM3| |]; apply DJ3;
            first [lia| apply Z.leb_le; vm_compute; reflexivity]. }
        assert (SCR3 : scratch_okA m3 d2 LA2).
        { eapply (A_hsiteA.scratch_okA_munchA W3 m2 m3 d2 d2 LA2); [exact SCR2| reflexivity| exact MU3| exact WM3| | | | |].
          1-4: apply DJ3; first [lia| apply Z.leb_le; vm_compute; reflexivity].
          intros [[p A0] k] Hb.
          assert (HbL : In (p, A0, k) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          fold (A_minvA.LBa F LA2 LBL2) in HP2.
          pose proof (A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 HbL) as (BK2 & BS2 & BT2).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                        (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
          cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
          unfold ab3_addr, ab3_size in BK2, BS2, BT2 |- *. cbn [fst snd] in BK2, BS2, BT2 |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK2.
          destruct SHS as (SH1 & SH2 & _).
          unfold W3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite VHO.
          clear - DJ BK2 BS2 BT2 SH1 SH2 SR VSZ ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; lia. }
        assert (SZ3' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m3 (ac_sp F) ARM_STACK_A).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, shz0, u8ro in SZ2, SZ3 |- *.
          eapply (A_hsiteA.bytes_at_zero_patchA m2 m3 W3); [exact SZ2| exact SZ3| exact MU3|].
          intros x Hx Hn. rewrite A_minvA.nshz_val in Hx, Hn by (clear - ALO ALS AL; unfold ARM_STACK_A in *; lia).
          unfold W3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws. cbn [outside]. rewrite VHO.
          rewrite A_minvA.nshz_val by (clear - ALO ALS AL; unfold ARM_STACK_A in *; lia).
          rewrite !A_minvA.shadow_of_div in *.
          pose proof (FKA _ INF) as VBK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in VBK.
          clear - Hx Hn SR VBK VSZ ALO ALS AL AAB AB47 A32. unfold V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A in *.
          repeat split; try exact I; Z.div_mod_to_equations; lia. }
        assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr slot d2) cK).
        { unfold cK. pose proof (A_hsiteA.vm_rel_hclrHA hp LR_HP_NONE F d2 c2 (Z.of_N slot) REL2 ltac:(lia)
                                   ltac:(rewrite HL16; unfold NHANDLES; lia)) as X.
          rewrite N2Z.id in X. exact X. }
        assert (PWSK : set_nthN slot (pws cK) p0 = pws c2).
        { unfold cK. pose proof (A_hsiteA.pws_hclear_restoreA c2 (Z.of_N slot) kind p0 n0 NTH ltac:(lia)) as X.
          rewrite N2Z.id in X. exact X. }
        assert (MKc : MemInvKcA librep hp AI glob_shzA F RNG slot p0 d2 s m3 cK LA2 LBL2).
        { pose proof LAWS as [_ _ GSF ACIF ACIB _ _ _ _ _ _ _ _].
          apply (A_hsiteA.minvK_closeHA librep hp AI glob_shzA LR_FRAMEc LR_VM GSF ACIF ACIB F RNG d2 d2 s m2 m3 W3 c2 cK LA2 LBL2 errv2
                   slot p0 MO2 ASITE MU3 WM3 WA3 MI3 ST3 SO3 SZ3' SCR3 V3 RELK WF2 eq_refl PWSK); reflexivity. }
        (* the destructor (kill_stmtA at deflateEnd / inflateEnd, entered by dsl_hclear's tail jump) *)
        unfold kill_stmtA in KSt.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (KSt RNG s); [exact ASITE| exact FP| exact MKc| exact DI2| | | reflexivity| reflexivity| | reflexivity| exact FRM].
          - rewrite unsigned_lit by (clear - ALO ALS AL AAB AB47; unfold ARM_STACK_A in *; lia).
            clear - ALS. unfold ARM_STACK_A, KILL_STACK_A in *. lia.
          - rewrite unsigned_lit by (clear - ALO ALS AL AAB AB47; unfold ARM_STACK_A in *; lia). clear - A32. Z.div_mod_to_equations. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_HCLEAR. rewrite unsigned_lit by lia. vm_compute. reflexivity. }
        cbv beta. intros [[] dk] st4 RNG4 ms4 [FK4 PO4]. unfold kill_postA in PO4. cbn [snd] in PO4.
        destruct PO4 as (k0 & k1 & k2 & ka0 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3 & k4 & k5 & k6 & FR4 & fc4 & m4 & -> & FRM4
                         & MC4 & PR34 & PA4 & STK4 & DINV4 & KF4 & WMk).
        (* ret true; back at +0x2560: the dropped = 1 note's arguments *)
        unfold QK. cbv beta. cbn [fst snd].
        apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_HCLEAR)) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_HCLEAR)
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_found_note _ RNG4 (flag_val c P)); [exact FV01|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
        apply A_hsiteA.implMDA_bindD_cps.
        rewrite <- KFV.
        replace (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU_DSL_NOTE) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.A_DSL_NOTE)
          by (apply bv_eq; vm_compute; reflexivity).
        pose proof (kill_frame_pcfe _ _ KF4) as (PCk & FEk & OBk & _ & _).
        pose proof (sd_h_pcfe d2 (set_nthN slot (d_h d2) h_empty)) as (PCh & FEh & OBh).
        unfold hclr in PCk, FEk, OBk.
        assert (OB4 : d_out_bytes dk + 239 < 2^63) by (rewrite OBk, OBh; destruct MF02; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia).
        assert (PC4 : d_pc dk <= d_fe dk) by (rewrite PCk, FEk, PCh, FEh; exact PC2).
        assert (FP4 : fpA F RNG4) by (fpAk FK4; exact FP).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { change (wz 1) with (wz (Z.b2z true)).
          eapply (NOTE25 F RNG4 dk st4 m4 cK kf true OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE1 (ac_sp F));
            [ exact ASITE | exact FP4 | exact MC4 | exact SMF0 | exact SMF3
            | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
            | clear - ALO ALS AL AAB AB47; unfold ARM_STACK_A in *; lia | lia | clear - A32; Z.div_mod_to_equations; lia
            | exact OB4 | exact FRM4 ]. }
        cbv beta. intros [[] d5] st5 RNG5 ms5 (FK5 & PO5).
        destruct PO5 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FRM5 & Ed5 & MC5
                         & PR45 & MU5 & WM5 & KP5).
        cbn [snd] in Ed5, MC5 |- *. subst d5.
        apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE1)) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_RET_NOTE1)
          by (apply bv_eq; vm_compute; reflexivity).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.au25_tail0.
        replace (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A25_proof.AU25_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
          by (apply bv_eq; vm_compute; reflexivity).
        set (d5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (end_lineA kf true) dk) in *.
        set (c5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 cK (end_lineA kf true)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted cK (zlength (end_lineA kf true)))) in *.
        assert (LL : zlength (end_lineA kf true) <= 239) by (unfold end_lineA; destruct kf; vm_compute; intros HH; discriminate HH).
        assert (MF45 : mf 1 dk (vnote_d true (end_lineA kf true) dk)) by (apply vnote_d_mf; [exact LL| exact PC4]).
        change (vnote_d true (end_lineA kf true) dk) with d5 in MF45.
        assert (MF2k : mf (0 + 0) d2 dk).
        { eapply mf_trans; [apply sd_h_mf; exact PC2| apply (kill_frame_mf _ _ KF4); unfold hclr; rewrite PCh, FEh; exact PC2| lia| lia]. }
        assert (MF05 : mf (0 + (0 + 0) + 1) d d5).
        { eapply mf_trans; [eapply mf_trans; [exact MF02| exact MF2k| lia| lia]| exact MF45| lia| lia]. }
        assert (DI5 : dinv d5).
        { change d5 with (vnote_d true (end_lineA kf true) dk). apply vnote_d_dinv; [exact LL| exact OB4| exact DINV4]. }
        assert (PLP5 : 0 < Z.of_nat (length (d_prog d5))) by (rewrite (mf_prog _ _ _ MF05); exact PLP).
        pose proof (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG5 d5 st5 m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
        pose proof MO5 as (V5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG5 d5 st5 m5 c5 ASITE MC5 PLP5)
          as (WFC5 & _).
        assert (FK5' : AFpZone.fpk (ac_L F) RNG RNG5) by (eapply AFpZone.fpk_trans; [exact FK4| exact FK5]).
        assert (PR05 : presFA AI F (winVA F) m m5).
        { eapply (ASpPres.presFA_trans AI); [exact PR02|]. eapply (ASpPres.presFA_trans AI); [| exact PR45].
          eapply (ASpPres.presFA_trans AI).
          - apply (A_minvA.presF_armA AI F RNG s LA2 LBL2 m2 m3 W3 [] HP2 ASITE MU3 WM3 WA3). intros iv [].
          - eapply (ASpPres.presFA_weaken AI F (fun _ => False) (winVA F) m3 m4 PR34). intros a []. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_generic _ F RNG5 c5 FR5 fc5 WFC5 m5 (Z.of_N 25) 0);
          [ lia | lia | | exact V5 | exact MI5 | ].
        + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [fpAk FK5; exact FP4|].
          eapply (pslotsA_presF F m m5); [clear - ALO ALS AL; unfold ARM_STACK_A in *; lia| lia| exact SLT47| | exact PR05| exact PSL].
          clear - VSZ VBB ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia.
        + eapply (EXIT25 F RNG RNG5 d d5 st5 m m5 c5 0); [exact AOK| exact S1SP| exact SLT47| exact FRM5| lia| exact NOK| exact NLE| exact NSK
            | exact FK5'| exact MC5| exact PSL| exact PSC| exact PR05| exact DI5
            | eapply (mf_arm_frame (0 + (0 + 0) + 1)); [exact MF05| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]]. }
      eapply (HCLR _ RNG (V_A F) (Z.of_N slot) (ac_sp F) (ac_lo F) c2 kind p0 n0 m2 FR fc);
        [ exact V2 | exact WFC2 | unfold V_A, A_V_OFF in *; clear - FR32; Z.div_mod_to_equations; lia | exact RV1
        | exact VIM1 | exact MI2 | lia | exact NTH | exact RT2 | exact SZV2 | exact VH2 | exact ST2 | lia
        | clear - ALS; unfold ARM_STACK_A in *; lia | clear - VSZ VBB ALO; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia
        | clear - A32; Z.div_mod_to_equations; lia | lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ2 |- *;
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ2]; clear - ALS ALO AL AAB AB47; unfold ARM_STACK_A in *; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | exact FIMG | exact FV | exact FVS
        | | | | ].
      + intros E0. exfalso. clear - E0 KR. subst kind. destruct kf; discriminate E0.
      + intros N0 N3 N4. exfalso. subst kind. destruct kf; [apply N3| apply N4]; reflexivity.
      + intros EK m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 HM.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        destruct (proj1 KD EK) as (z & ds & EP).
        unfold z_killD. rewrite EP.
        exact (KN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkillD_def (amallocD RESV) afreeD z ds)
                  m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 (KILL_DEF F d2 slot z ds p0 EP) HM).
      + intros EK m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 HM.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        destruct (proj1 KI EK) as (z & ist & EP).
        unfold z_killD. rewrite EP.
        exact (KN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END (zkillD_inf (amallocD RESV) afreeD z ist)
                  m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 (KILL_INF F d2 slot z ist p0 EP) HM).
  Qed.

  (**      the budget fields kept at 25 lift arm_stmtA 25 to the composition's form (ArmBudA.arm_stmtAxB_of0) *)
  Theorem end_A_xB : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 25%N.
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0 RESV zstepD zkill_def zkill_inf zser_def zser_inf
             librep hp AI glob_shzA exit_kitA 25%N BK25 BKK25 end_A).
  Qed.
End Arm25A.

(* ====================================================================== *)
(** ** AU_A25 at the AU instance (RA-1 edition 2): librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
    ZtRepA.tfpA, hp := LibRepA.hpA. The librep / hp laws come from the representation laws RL by LibRepAP.LIB_LAWS_A_ok
    (          's RA-2 form: Hypothesis RL : LibRepA.rep_lawsA, discharged by the composition) *)
(* ====================================================================== *)
Section Arm25Inst.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

  Hypothesis Z25 : zstepD 25%N = ZArmsGen.op_end (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis RL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END
      (zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Hypothesis KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END
      (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis HCLR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt.
  Hypothesis BK25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  Hypothesis BKK25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.

  Theorem AU_A25_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A25.AU_A25_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A25.AU_A25_stmt.
    eapply end_A_xB;
      first [ exact Z25 | exact LAWS | exact KILL_DEF | exact KILL_INF | exact NSITE | exact HCLR | exact BK25 | exact BKK25
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_hp_noneA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_kindsA _ _ LL) ].
  Qed.
End Arm25Inst.
