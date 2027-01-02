(*           (               ),             the machine pieces of PLAIN ARM 4 (OP_DEF_PARAMS) inlined in target_run, on
   the FROZEN r2 plain pin (api r2         ,            , lps         ).                 11-15                            
   (      , edition h1): the same pieces (dp_s0 .. dp_s8, the inlined K_DEF hset copy) with the r2 offsets, the r2 frame
   (Tr2/PSpFrame: V = SPF + 520, hn = SPF + 280, pend / bits at SPF + 1168 / SPF + 1220, frame 1328) and the r2 registers:
   - the statics pointer is s8 (11-15: s6);
   - the two SKIP exits and the main exit go to the shared accounting tail P_ACCT = target_run+0x3acc (11-15: P_TAIL_GENERIC);
   - the bounded u16 parks s10 (cfg_len) in s6 and s3 (the op) in s10; the end puts back s3 := s10, s10 := s6,
     s6 := the band word at SPF + 208 (pk_cfg), and sets s4 := SPF + 712 (11-15: s4 := the prime at SPF + 280, s3 := s10).
   r2 arm 4, symbol + offset (165 instructions with the accounting tail):
     +0x750  sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def                                   (dp_s0)
     +0x760  ld a2,536(sp) ; ld a1,552(sp) ; mv s0,a0 ; the two operand bytes INLINE (level = b % 11 - 1 in s1,
             strategy = b % 5 in s2; +0x770 .. +0x7c0 and +0x145c .. +0x1490) up to +0x1494                     (dp_s1)
     +0x1494 sw zero,1168(sp) ; sw zero,1220(sp) ; li s11,2 ; s == NULL -> P_ACCT | ld a0,16(s8) ; sc_out == NULL
             -> P_ACCT | ld a3,280(sp) ; or a3,a3,256 ; li a5,16 ; add a4,sp,728 : the scan's loop head         (dp_s2)
     +0x14c4 the inlined dsl_hset copy (K_DEF = 3); miss step +0x14dc; hit store +0x2584; join +0x2588   (hsetP_14c4)
     +0x2588 sd zero,0(s0) ; sw zero,8(s0) ; sd a0,24(s0)                                                      (dp_s3a)
     +0x2594 the bounded u16 INLINE (mv s6,s10 ; mv s10,s3 on the way) ; u mod 16385 into s4                  (dp_s3b)
     +0x2610 sw s4,32(s0) ; mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; jal deflateParams                                 (dp_s3c)
     +0x2624 mv s3,a0 ; add a1,sp,1168 ; add a2,sp,1220 ; mv a0,s0 ; jal deflatePending                        (dp_s4)
     +0x2638 lw a5,1168(sp) ; lw a6,1220(sp) ; a1 = the format ; a0 = V ; a2 = s1 ; a3 = s2 ; a4 = s3 ; jal dsl_note (dp_s5)
     +0x265c lw a0,32(s0) ; bgeu a0,s4,+0x2680 | ld a3,16(s8) ; subw a4,s4,a0 ; a1 = "  out" ; a0 = V ; a2 = s3 ;
             jal dsl_report                                                                                    (dp_s6)
     +0x2680 add a0,sp,520 ; mv a1,s0 ; jal note_msg                                                           (dp_s7)
     +0x268c sd zero,24(s0) ; sw zero,32(s0) ; snez s11,s3 ; j +0x2774 ; add s4,sp,712 ; j +0x2c24 ; mv s3,s10 ;
             mv s10,s6 ; ld s6,208(sp) ; j +0x3acc                                                             (dp_s8)
   The small image-free helpers the 11-15 head took from H_hsetP (the hset kit), P_tr_M (rdbyte, obyte_in / obyte_out,
   shl8_256) and P_u16_u64 (obyte, u16_fun) are restated and proved here (their sources named at each): those 11-15 modules
   reach the 11-15 vocabulary and are not built for r2. No hypothesis in this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* pws *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64.   (* obyte, u16_fun (     ,       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A04_head () := KReplay.lz_vm "##/$K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP3Tr22Pf:P_A04_head:checkFrom4C!tA13Nat;of_num_uint!u$26Number4uint01!sC27Decimal!sD%3!sD@8!sD@5!sD@:!sD@6!sD@!u&-7!uB%s7BinNums1Z01!w,rf16385_chk!tE@2!sD=8positive!sKI3!sKG1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** the arm's cut points (r2, symbol + offset)                          *)
(* ===================================================================== *)
Definition P_DP_ENTRY : Z := (addr! (AddrP.f_target_run + 0x750)).        (** = P_ARM_ENTRY 4 *)
Definition P_DP_RET_WD : Z := (addr! (AddrP.f_target_run + 0x760)).       (** ra of the jal want_def *)
Definition P_DP_NN : Z := (addr! (AddrP.f_target_run + 0x1494)).          (** pend = bits = 0 ; the two NULL tests *)
Definition P_HS_LOOP : Z := (addr! (AddrP.f_target_run + 0x14c4)).        (** the K_DEF hset copy's loop head *)
Definition P_HS_MISS : Z := (addr! (AddrP.f_target_run + 0x14dc)).        (** its miss step *)
Definition P_HS_JOIN : Z := (addr! (AddrP.f_target_run + 0x2588)).        (** its join *)
Definition P_DP_U16 : Z := (addr! (AddrP.f_target_run + 0x2594)).         (** the inline bounded u16 *)
Definition P_DP_AO : Z := (addr! (AddrP.f_target_run + 0x2610)).          (** avail_out := oc ; the deflateParams call *)
Definition P_DP_RET_PARAMS : Z := (addr! (AddrP.f_target_run + 0x2624)).  (** ra of the jal deflateParams *)
Definition P_DP_RET_PEND : Z := (addr! (AddrP.f_target_run + 0x2638)).    (** ra of the jal deflatePending *)
Definition P_DP_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x265c)).    (** ra of the jal dsl_note *)
Definition P_DP_MSG : Z := (addr! (AddrP.f_target_run + 0x2680)).         (** the note_msg call = ra of the jal dsl_report *)
Definition P_DP_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x268c)).     (** ra of the jal note_msg *)
Definition P_DP_WANT_DEF : Z := AddrP.f_want_def.
Definition P_DP_PARAMSF : Z := AddrP.f_deflateParams.
Definition P_DP_PENDING : Z := AddrP.f_deflatePending.
Definition P_DP_NOTE : Z := AddrP.f_dsl_note.
Definition P_DP_REPORT : Z := AddrP.f_dsl_report.
Definition P_DP_NOTE_MSG : Z := AddrP.f_note_msg.
Definition P_FMT_DEF_PARAMS : Z := AddrP.a_target_run_53.   (** .rodata "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" *)
Definition P_STR_OUT4 : Z := AddrP.a_target_run_54.         (** .rodata "  out" *)

Lemma P_DP_ENTRY_arm : P_DP_ENTRY = P_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.
Lemma P_DP_EXIT_acct : (addr! (AddrP.f_target_run + 0x3acc)) = P_ACCT.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** small image-free facts                                              *)
(* ===================================================================== *)

(** the payload byte reader obyte / u16_fun:      's D17b/DP/Tr2/Sp/P_u16_u64 (      ; RULING      imported, not copied).
    (11-15 D17b/DP/Sp/P_tr_M.obyte_out / obyte_in / shl8_256, restated) *)
Lemma obyte_out : forall fe payload pc, fe <= pc -> obyte fe payload pc = (0, pc).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [lia| reflexivity]. Qed.
Lemma obyte_in : forall fe payload pc, pc < fe -> obyte fe payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [reflexivity| lia]. Qed.
Lemma shl8_256 : forall b, Z.shiftl b 8 = 256 * b.
Proof. intros b. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.

(** a byte read at [pc] (11-15 D17b/DP/Sp/P_tr_M.rdbyte, restated) *)
Ltac rdbyte payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegs _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

(** a goal [l = r] between two functions of the byte [b], by enumeration (11-15 P_dparams_head.byte_fun_eq4) *)
Ltac byte_fun_eq4 b :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern b in l) in let R := (eval pattern b in r) in
    lazymatch L with ?gl _ => lazymatch R with ?gr _ =>
      let E := fresh "EB" in
      pose proof (byte_cases (fun x => Z.eqb (gl x) (gr x)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.

(** [snez] of a signed int: the two renderings the stepper gives (11-15 P_dparams_head.snez_mod4 / snez_land4) *)
Lemma snez_mod4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 18446744073709551616) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity|].
  assert (0 < rcv mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcv 0).
    - rewrite <- (Z.mod_add rcv 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  replace (0 <? rcv mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma snez_land4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? Z.land rcv 18446744073709551615) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact (snez_mod4 rcv R).
Qed.

(** brute-force check of an identity on [i, i + k) (11-15 P_dparams_head.checkFrom4 / checkFrom4_sound) *)
Fixpoint checkFrom4 (k : nat) (i : Z) (f : Z -> bool) : bool := match k with O => true | S k' => f i && checkFrom4 k' (i + 1) f end.
Lemma checkFrom4_sound : forall k i f, checkFrom4 k i f = true -> forall b, i <= b < i + Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros i f H b Hb; [lia|]. cbn [checkFrom4] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b i) as [->|NE]; [exact H1|]. apply (IH (i + 1) f H2). lia.
Qed.

(** the inline dsl_bounded(V, 16384) on the u16 value (+0x25e4 .. +0x260c: lui ; sll ; sll ; mulhu ; srl ; sll ; or ; lui ;
    sub ; addw ; and) is u mod 16385. The stepper's term, written out ([f16385], read off the stepper's goal), checked on all
    65536 values in FOUR separate lemmas of 16384 values each (    size gate: 11-15's single check, P_dparams_head.mod16385_rw4,
    took 3 s in the tactic and 3.4 s at Qed) *)
Definition f16385 (z : Z) : Z :=
  Z.land
    (Z.land
       (z + - Z.lor
              (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl z 48) 18446744073709551615 * 4294770688) 64)
                                                  18446744073709551615) 30) 14) 18446744073709551615)
              (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl z 48) 18446744073709551615 * 4294770688) 64) 18446744073709551615) 30))
       18446744073709551615)
    65535.
Definition f16385_chk (x : Z) : bool := Z.eqb (f16385 x) (x mod 16385).
Lemma f16385_c0 : checkFrom4 16384 0 f16385_chk = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A04_head ()) [] "##$?p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003=g003\g0049g004Wg0055g005Sg0061g006OO1!s$/g006mg007KO3Q11O3do").
Qed.
Lemma f16385_c1 : checkFrom4 16384 16384 f16385_chk = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A04_head ()) [] "##%9p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003=g003\g0049g004Wg0055g005Sg0061g006OO1!s$/g008dg009BS12Q!s%Ig009g!sm1!s$3g007KO3Q11O3do").
Qed.
Lemma f16385_c2 : checkFrom4 16384 32768 f16385_chk = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A04_head ()) [] "##%>p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003=g003\g0049g004Wg0055g005Sg0061g006OO1!s$/g008dg009BS12Q!s%Lg009g!sp1!s$5g007KO3Q11O3do").
Qed.
Lemma f16385_c3 : checkFrom4 16384 49152 f16385_chk = true. Proof. ltac2:(KReplay.run1z (kr_t_P_A04_head ()) [] "##%@p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003=g003\g0049g004Wg0055g005Sg0061g006OO1!s$/g008dg009BS12Q!s%Ig00:Lg009g!sr1!s$5g007KO3Q11O3do").
Qed.
Lemma f16385_ok : forall u, 0 <= u < 65536 -> f16385 u = u mod 16385.
Proof.
  intros u U. apply Z.eqb_eq. change (f16385_chk u = true).
  change (Z.of_nat 16384) with 16384 in *.
  destruct (Z_lt_le_dec u 16384) as [A|A]; [apply (checkFrom4_sound 16384 0 _ f16385_c0); change (Z.of_nat 16384) with 16384; lia|].
  destruct (Z_lt_le_dec u 32768) as [B|B]; [apply (checkFrom4_sound 16384 16384 _ f16385_c1); change (Z.of_nat 16384) with 16384; lia|].
  destruct (Z_lt_le_dec u 49152) as [C|C]; [apply (checkFrom4_sound 16384 32768 _ f16385_c2); change (Z.of_nat 16384) with 16384; lia|].
  apply (checkFrom4_sound 16384 49152 _ f16385_c3). change (Z.of_nat 16384) with 16384. lia.
Qed.
Ltac mod16385_rw4 u UR :=
  lazymatch goal with |- evt _ _ (MS ?rr _ _ _ _ _ _) =>
    lazymatch rr with context [Z_to_bv 64 (Z.land ?e 65535)] =>
      change (Z.land e 65535) with (f16385 u); rewrite (f16385_ok u UR)
    end end.

(** the machine's u16: (hi << 8) | lo (11-15 P_dparams_head.lor_u16_4) *)
Lemma lor_u16_4 : forall b0 b1, 0 <= b0 < 256 -> Z.lor (256 * b1) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0.
  assert (L : Z.land (256 * b1) b0 = 0).
  { replace b0 with (Z.land (Z.ones 8) b0) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; cbn; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. replace (256 * b1) with (b1 * 2^8) by (cbn; lia).
    rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.

(* ===================================================================== *)
(** ** the hset kit (11-15 D17b/DP/Sp/H_hsetP.v lines 30-140, restated word for word)                                   *)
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

(** the relation (11-15 D17b/DP/Sp/H_hsetP.v lines 239-323, restated word for word) *)
Definition hset_cP (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).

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

(* ===================================================================== *)
(** ** the pieces                                                          *)
(* ===================================================================== *)

(** +0x750: hn := 0 (the line band's word at SP + 280) ; want_def(V, &hn) *)
Lemma dp_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall m', munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold P_DP_ENTRY, P_DP_WANT_DEF, P_DP_RET_WD in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 280) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(** +0x760: back from want_def (a0 = the stream word): s0 := it ; the two operand bytes INLINE: level = b0 % 11 - 1 into
    s1, strategy = b1 % 5 into s2 (a missing byte reads as 0) ; on to +0x1494 with a1 = the frame's end, a2 = the new pc *)
Lemma dp_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SP ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> 0 <= pv < 2^64 ->
  (forall (m' : word -> option byte) (z10 z13 z14 w9 w18 : word),
     let '(b0, p1) := obyte (mv_frame_end v) payload (mv_pc v) in
     let '(b1, p2) := obyte (mv_frame_end v) payload p1 in
     w9 = Z_to_bv 64 (b0 mod 11 - 1) -> w18 = Z_to_bv 64 (b1 mod 5) ->
     VAT psegs m' (SP + 520) (set_pc v p2) -> munch [(SP + 536, SP + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) w9 z10 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 p2) z13 z14 x15 x16 x17
                      w18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_NN) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL PVR K. unfold P_DP_RET_WD, P_DP_NN in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 536, SP + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld a2,536(sp) ; ld a1,552(sp) ; mv s0,a0 ; bgeu a2,a1 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{ (* nothing left: +0x145c li s1,-1 ; bgeu a2,a1 (taken) ; +0x7bc li s2,0 ; j +0x1494 *)
      br_t Br. clear Br. zstep. zstep. br_t Br. clear Br. zstep. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v)) in K by lia.
      eapply K; [apply bv_eq; vm_compute; reflexivity| reflexivity| | exact MU| exact WM| exact MI].
      replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  br_f Br. clear Br.
  (* ld a0,520(sp) ; add a0,a0,a2 ; add a2,a2,1 ; sd a2,536(sp) ; lbu a0,0(a0) *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  (* li a3,117 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; li a4,11 ; mul ; subw ; zext.b s1 ; add s1,-1 *)
  do 13 zstep.
  (* bltu pc+1,fe -> +0x1464 *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [L1|G1].
  2:{ br_f Br. clear Br. (* +0x7bc li s2,0 ; j +0x1494 *) zstep. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 1)) in K by lia.
      eapply K; [| reflexivity| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
      f_equal. byte_fun_eq4 (zbyte_at payload (mv_pc v)). }
  br_t Br. clear Br.
  (* +0x1464: ld a0,520(sp) ; add a0,a0,a2 ; add a2,a2,1 ; sd a2,536(sp) ; lbu a0,0(a0) *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 1) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
  (* li a3,205 ; mul ; srl 10 ; sll a4,a3,2 ; subw ; subw ; zext.b s2 *)
  do 7 zstep.
  eapply K; [| | unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - f_equal. byte_fun_eq4 (zbyte_at payload (mv_pc v)).
  - f_equal. byte_fun_eq4 (zbyte_at payload (mv_pc v + 1)).
Qed.

(** +0x1494: pend := 0 ; bits := 0 (the locals at SP + 1168 / SP + 1220) ; s11 := 2 ; s == NULL or sc_out == NULL -> the
    accounting tail | the hset copy's registers (a3 = hn | DEF_USED, a5 = 16, a4 = V + 208 = SP + 728) at its loop head *)
Lemma dp_s2 : forall (Q : machine_state -> Prop) (SP pv sout hnv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= sout < 2^64 -> 0 <= hnv < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1168) [C4 j1] -> rw_cells psegs m (SP + 1220) [C4 j2] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (* s = NULL or sc_out = NULL: the accounting tail with s11 = 2 (DSL_SKIP) *)
  (forall m' (z10 : word), pv = 0 \/ sout = 0 -> munch [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1220) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 z10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* both there: at the hset copy's loop head *)
  (forall m', pv <> 0 -> sout <> 0 -> munch [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1220) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 sout) x11 x12 (Z_to_bv 64 (Z.lor hnv 256)) (Z_to_bv 64 (SP + 728)) (Z_to_bv 64 16) x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_HS_LOOP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR SOR HNR MI F1 F2 SO HN KS KC.
  unfold P_DP_NN, P_HS_LOOP, P_ACCT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1168(sp) ; sw zero,1220(sp) ; li s11,2 ; bnez s0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x3acc *) zstep.
    eapply (KS _ _); [left; reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [SZ|SNZ].
    + subst sout. br_f B1. try clear B1. (* j +0x3acc *) zstep.
      eapply (KS _ _); [right; reflexivity| exact MU| exact WM| | |]; assumption.
    + br_t B1. try clear B1.
      (* ld a3,280(sp) ; or a3,a3,256 ; li a5,16 ; add a4,sp,728 *)
      zstep. zstep. zstep. zstep.
      eapply (KC _); [exact PNZ| exact SNZ| exact MU| exact WM| | |]; assumption.
Qed.

(* ===================================================================== *)
(** ** the K_DEF copy of the inlined dsl_hset at +0x14c4 (11-15 Site_1470 with the r2 offsets)                         *)
(* ===================================================================== *)
Section Site_14c4.
  (** PTR = a4, NVAL = a3, CNT = a5, T = a6, KREG = a7 (li 3 every round), OLD = s0. *)
  Lemma hsetP_14c4_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
    mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y14 y15 y16 y17 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 x11 x12 (Z_to_bv 64 n) y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 x11 x12 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold P_HS_LOOP, P_HS_JOIN in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegs m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    (* the shared continuation at +0x14dc: slot j missed *)
    assert (NEXT : forall x16' x17' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 x11 x12 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x14dc))) fc None m (seg_rom psegs))).
    { intros x16' x17' MISS.
      pose proof (hset_updP_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      (* add a5,a5,-1 ; add a4,a4,24 ; bnez a5 *)
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. (* j +0x2588 *) zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    (* lw a6,-16(a4) ; li a7,3 ; bne a6,a7 *)
    zstep. rewrite (sx32_small kj) by lia.
    zstep. zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    (* ld a6,-8(a4) ; bne a6,s0 *)
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_f K2. try clear K2. subst kj pj.
    (* j +0x2584 ; sd a3,0(a4): the rest of V kept boxed so the store's step transports only slot j *)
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
    subst hA. eapply (hslot_close_hit m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  (** THE K_DEF COPY at +0x14c4, from its loop head with j = 0 *)
  Lemma hsetP_14c4 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y14 y15 y16 y17 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 x11 x12 (Z_to_bv 64 n) y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_HS_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 x10 x11 x12 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HS_LOOP) fc None m (seg_rom psegs)).
  Proof.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (hsetP_14c4_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_14c4.

(** +0x2588, the hset's join (a0 = sc_out): next_in := 0 ; avail_in := 0 ; next_out := sc_out *)
Lemma dp_s3a : forall (Q : machine_state -> Prop) (pv sout : Z) (w0 w8 w24 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 112 <= 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] ->
  (forall m', munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 sout) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_U16) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 sout) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_HS_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVH SOR MI C0 C8 C24 K. unfold P_HS_JOIN, P_DP_U16 in *.
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s0) ; sw zero,8(s0) ; sd a0,24(s0) *)
  do 3 zstep.
  eapply K; eassumption.
Qed.

(** +0x2594 (a1 = the frame's end, a2 = pc): the bounded u16 INLINE: two operand bytes (a missing byte reads as 0), little
    endian, then oc = u mod 16385 into s4 ; s6 := s10 and s10 := s3 on the way (r2) *)
Lemma dp_s3b : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SP ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  (forall (m' : word -> option byte) (z10 z11 z12 z13 w20 : word),
     let '(u, p2) := u16_fun (mv_frame_end v) payload (mv_pc v) in
     w20 = Z_to_bv 64 (u mod 16385) ->
     VAT psegs m' (SP + 520) (set_pc v p2) -> munch [(SP + 536, SP + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 x14 x15 x16 x17
                      x18 x19 w20 x21 x26 x23 x24 x25 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_AO) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_U16) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL K. unfold P_DP_U16, P_DP_AO in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 536, SP + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold u16_fun in K.
  vat_open V.
  (* bgeu a2,a1 -> +0x25b0 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{ (* nothing left: li a3,0 ; mv s6,s10 ; mv s10,s3 ; bgeu a2,a1 (taken) ; li a0,0 ; or a0,a0,a3 ; the eleven *)
      br_t Br. clear Br. zstep. zstep. zstep. zstep. br_t Br. clear Br. zstep. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v)) in K by lia.
      do 11 zstep.
      eapply K; [apply bv_eq; vm_compute; reflexivity| | exact MU| exact WM| exact MI].
      replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  br_f Br. clear Br.
  (* ld a0,520(sp) ; add a0,a0,a2 ; add a2,a2,1 ; sd a2,536(sp) ; lbu a3,0(a0) ; j ; mv s6,s10 ; mv s10,s3 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v) PB. zstep. zstep. zstep.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  (* bgeu pc+1,fe -> +0x25dc *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [L1|G1].
  2:{ (* one byte: li a0,0 ; or a0,a0,a3 ; the eleven *)
      br_t Br. clear Br. zstep. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 1)) in K by lia.
      do 11 zstep.
      eapply K; [| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
      f_equal. byte_fun_eq4 (zbyte_at payload (mv_pc v)). }
  br_f Br. clear Br.
  (* ld a0,520(sp) ; add a1,a2,1 ; sd a1,536(sp) ; add a0,a0,a2 ; lbu a0,0(a0) ; sll a0,a0,8 ; j ; or a0,a0,a3 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 1) PB. zstep. rewrite shl8_256. zstep. zstep.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
  rewrite (lor_u16_4 (zbyte_at payload (mv_pc v)) (zbyte_at payload (mv_pc v + 1))) by lia.
  remember (zbyte_at payload (mv_pc v) + 256 * zbyte_at payload (mv_pc v + 1)) as u eqn:Eu in *.
  assert (UR : 0 <= u < 65536) by lia.
  (* lui ; sll ; sll ; mulhu ; srl ; sll ; or ; lui ; sub ; addw ; and s4 *)
  do 11 zstep.
  mod16385_rw4 u UR.
  eapply K; [reflexivity| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** +0x2610: avail_out := oc ; deflateParams(s, level, strategy) *)
Lemma dp_s3c : forall (Q : machine_state -> Prop) (pv oc : Z) (lvw stw w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 112 <= 2^64 -> 0 <= oc < 2^31 -> mem_inv psegs m -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall m', munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 oc)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_PARAMS) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) lvw (Z_to_bv 64 pv) lvw stw x13 x14 x15 x16 x17
                      stw x19 (Z_to_bv 64 oc) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_PARAMSF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) lvw x10 x11 x12 x13 x14 x15 x16 x17
                   stw x19 (Z_to_bv 64 oc) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_AO) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVH OCR MI C32 K. unfold P_DP_AO, P_DP_RET_PARAMS, P_DP_PARAMSF in *.
  pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw s4,32(s0) ; mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; jal deflateParams *)
  do 5 zstep.
  eapply K; eassumption.
Qed.

(** +0x2624: back from deflateParams (a0 = rc): s3 := rc ; deflatePending(s, &pend, &bits) *)
Lemma dp_s4 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 1168)) (Z_to_bv 64 (SP + 1220)) x13 x14 x15 x16 x17
                   x18 rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_PENDING) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_PARAMS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DP_RET_PARAMS, P_DP_RET_PEND, P_DP_PENDING in *.
  (* mv s3,a0 ; add a1,sp,1168 ; add a2,sp,1220 ; mv a0,s0 ; jal deflatePending *)
  do 5 zstep. exact K.
Qed.

(** +0x2638: back from deflatePending: a5 := pend ; a6 := bits (32-bit loads from the locals) ; the note's arguments ;
    jal dsl_note (six register arguments, no stack word) *)
Lemma dp_s5 : forall (Q : machine_state -> Prop) (SP pend bits : Z) (lvw stw rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1168) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1220) [C4 (Z_to_bv 64 bits)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 lvw (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_DEF_PARAMS)
                   lvw stw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits)) x17
                   stw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 lvw x10 x11 x12 x13 x14 x15 x16 x17
                   stw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PR BR MI FP FB K. unfold P_DP_RET_PEND, P_DP_RET_NOTE, P_DP_NOTE, P_FMT_DEF_PARAMS in *.
  (* lw a5,1168(sp) ; lw a6,1220(sp) ; auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s2 ; mv a4,s3 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0x265c: back from the note: avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out) | +0x2680 *)
Lemma dp_s6 : forall (Q : machine_state -> Prop) (SP pv oc ao sout : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= ao <= oc -> oc < 2^31 -> 0 <= sout < 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (oc <= ao ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                      x18 rcw (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_MSG) fc None m (seg_rom psegs))) ->
  (ao < oc ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_STR_OUT4)
                      rcw (Z_to_bv 64 sout) (Z_to_bv 64 (oc - ao)) x15 x16 x17
                      x18 rcw (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DP_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 rcw (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AOR OCR SOR PV0 PVH MI C32 SO KS KR.
  unfold P_DP_RET_NOTE, P_DP_MSG, P_STR_OUT4, P_DP_REPORT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* lw a0,32(s0) ; bgeu a0,s4 *)
  zstep. rewrite (sx32_small ao) by lia.
  zstep.
  destruct (Z_le_gt_dec oc ao) as [GE|LT].
  - br_t B0. try clear B0. apply KS. exact GE.
  - br_f B0. try clear B0.
    (* ld a3,16(s8) ; subw a4,s4,a0 ; auipc a0 ; add a1,a0,"  out" ; add a0,sp,520 ; mv a2,s3 ; jal dsl_report *)
    do 7 zstep. rewrite (swrap32_id (oc - ao)) by lia.
    apply KR; lia.
Qed.

(** +0x2680: note_msg(V, s) *)
Lemma dp_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DP_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DP_MSG, P_DP_RET_MSG, P_DP_NOTE_MSG in *.
  (* add a0,sp,520 ; mv a1,s0 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x268c: back from note_msg: next_out := 0 ; avail_out := 0 ; s11 := (rc != 0) ; j +0x2774 ; s4 := SP + 712 ;
    j +0x2c24 ; s3 := s10 (the op, parked in dp_s3b) ; s10 := s6 (cfg_len, parked in dp_s3b) ; s6 := the band word at
    SP + 208 (pk_cfg) ; j +0x3acc: the accounting tail *)
Lemma dp_s8 : forall (Q : machine_state -> Prop) (SP pv rcv : Z) (w24 w32 opw lnw cfgw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> -2^31 <= rcv < 2^31 -> 0 < pv -> pv + 112 <= SP -> mem_inv psegs m ->
  rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  rw_cells psegs m (SP + 208) [C8 cfgw] ->
  (forall m', munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 opw (Z_to_bv 64 (SP + 712)) x21 cfgw x23 x24 x25 lnw (Z_to_bv 64 (if rcv =? 0 then 0 else 1)) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcv) x20 x21 lnw x23 x24 x25 opw x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DP_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 RR PV0 PVS MI C24 C32 C208 K. unfold P_DP_RET_MSG, P_ACCT in *.
  pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,24(s0) ; sw zero,32(s0) ; snez s11,s3 *)
  zstep. zstep. zstep.
  rewrite ?(snez_mod4 rcv RR), ?(snez_land4 rcv RR).
  (* j +0x2774 ; add s4,sp,712 ; j +0x2c24 ; mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j +0x3acc *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
