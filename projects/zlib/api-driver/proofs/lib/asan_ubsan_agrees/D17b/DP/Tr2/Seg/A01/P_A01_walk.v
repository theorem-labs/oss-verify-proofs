(*                      (api r2          PLAIN, pin            , lps         ): the MACHINE WALK of target_run segment P_A01 =
   ARM 1 (OP_COMPRESS), INLINED in target_run, entry target_run+0xae0 (P_ARM_ENTRY 1), the one exit into the shared
   accounting tail target_run+0x3acc (P_ACCT; row P_H1_ACCT walks it to P_ARM_EXIT) with s11 = 2 (skip) or s11 = (rc <> 0).
   PORT of the 11-15 D17b/DP/Sp/P_compressO_head.v (      , 156 instructions there) by symbol plus offset. The r2 arm is the
   same instruction sequence (                180 instructions with the tail), with these r2 changes only:
     - the statics register s6 -> s8 (r2 loop register file, Tr2/PSpFrame.plregs): ld a1,8(s8) / ld a0,16(s8);
     - V at SPF+536 -> SPF+520 (pc V+16 = sp+536, fe V+32 = sp+552, bits V+576 = sp+1096, nbits V+580 = sp+1100);
     - the dlen word SPF+296 -> SPF+280 (the r2 line buffer, Tr2 P_S_OFF);
     - frame 1344 -> 1328; the shared tail target_run+0x3c88 -> target_run+0x3acc;
     - offsets: 11-15 -> r2  +0xabc -> +0xae0 (entry), +0xae8 -> +0xb0c (ra stage_bytes), +0xaf0 -> +0xb14 (ra compressBound),
       +0x25a8 -> +0x2508 (refill), +0x25cc -> +0x252c, +0x25e0 -> +0x2540 (inline u16), +0x2604 -> +0x2564, +0x260c -> +0x256c,
       +0x2fc4 -> +0x2cdc (no byte), +0x2fd8 -> +0x2cf0, +0x2fe0 -> +0x2cf8, +0x2ff8 -> +0x2d10, +0x2ffc -> +0x2d14 (mod),
       +0x3028 -> +0x2d40 (MID), +0x307c -> +0x2d94, +0x3084 -> +0x2d9c, +0x308c -> +0x2da4, +0x30ac -> +0x2dc4, +0x30b0 -> +0x2dc8,
       +0x30d8 -> +0x2df0 (ra compress), +0x30f0 -> +0x2e08 (ra compress2), +0x30f4 -> +0x2e0c, +0x310c -> +0x2e24 (ra note 1),
       +0x3134 -> +0x2e4c (ra report), +0x3148 -> +0x2e60 (ra keep), +0x314c -> +0x2e64, +0x3164 -> +0x2e7c (ra note 2);
     - the three strings by content (                 +               on the pin): "compress lvl=%d in=%lu\n" = a_target_run_66,
       "  rc=%d dlen=%lu\n" = a_target_run_67, "  out" = a_target_run_54 (11-15: _69, _70, _55).
   The callee walk of compressBound is the shared SITE compressBound_seg_r2 (        R3; statement in
                                       ), a Section hypothesis here.
   KIT: obyte, u16_fun, u16_bounds and the u8 / flag definitions come from       's Tr2/Sp/P_u16_u64 and Tr2/Sp/P_aflag;
   VERBATIM local copies (           ) remain of PA_mut.v:56-72 (u16_val, u16_pc), P_frame_hdr.v:85-90 (u16_of_bytes64), P_uncompressO_head.v:101-106,
   181-216, 319-325 (u16_of_bytes64U, flag1_zeroU, flag1_resU, land1_cases, mod16385U, land64_nz2), P_zmisc.v:122-128
   (compressBound_small). They are to be replaced by the       imports of the same names when       is built.
   Closed proofs only (no open goal, no assumed constant). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag.   (*         P_u16_u64 8b9f59b7, P_aflag aefd9439 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import compressBound_seg_r2.   (*      the shared site root *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** KIT: verbatim 11-15 pure definitions and lemmas (see the header)   *)
(* ===================================================================== *)
(* the 11-15 P_u16_u64 / P_aflag definitions and lemmas: from       's Tr2/Sp/P_u16_u64 and Tr2/Sp/P_aflag (imports) *)

(** PA_mut.v:56-57 *)
Definition u16_val (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition u16_pc (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (mv_pc v)).

(** PA_mut.v:59-72 (pure; the core lemma uses u16_pre_next; u16_bounds from Tr2/Sp/P_u16_u64) *)
Lemma u16_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u16_pc v payload)).
Proof.
  intros v payload WF LE. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B]. unfold u16_pc.
  set (q := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.
Lemma u16_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u16_pc v payload)) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B].
  split; [apply u16_wf; assumption|]. cbn. unfold u16_pc in *. repeat split; try assumption; lia.
Qed.

(** P_frame_hdr.v:85-90 *)
Lemma u16_of_bytes64 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** P_uncompressO_head.v:101-106, 181-216, 319-325 *)
Lemma u16_of_bytes64U : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes64; assumption.
Qed.

Lemma flag1_zeroU : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.
Lemma flag1_resU : forall v P, mv_nbits v <> 0 ->
  flag_val v P = Z.land (mv_bits v) 1 /\ flag_vmc v P = set_bits (set_pc v (mv_pc v)) (Z.shiftr (mv_bits v) 1) (mv_nbits v - 1).
Proof.
  intros v P NZ. unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc.
  replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). split; reflexivity.
Qed.

Lemma land1_cases : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

Ltac mod16385U X :=
  match goal with |- context [Z_to_bv 64 (X + - ?e)] =>
    let Fb := (eval pattern X in (X + - e)) in
    lazymatch Fb with ?f _ =>
      let E16 := fresh "E16" in
      pose proof (zforallb_spec 65536 0 (fun x => Z.eqb (f x) (x mod 16385)) ltac:(vm_compute; reflexivity) X
                    ltac:(change (0 + Z.of_nat 65536) with 65536; lia)) as E16;
      cbv beta in E16; apply Z.eqb_eq in E16; rewrite E16; clear E16
    end
  end.

(**     (no sentence over 2 s): the reciprocal of 16385 SYMBOLICALLY, in place of mod16385U's 65536-value enumeration
    (3.7 s + a 3.3 s Qed). The term is the one zstep leaves after the nine instructions at target_run+0x2d14 (lui a5,0xfffd ;
    sll a6,a0,48 ; sll a5,a5,4 ; mulhu ; srl 30 ; sll 14 ; or ; lui ; sub): with 4294770688 = 65533 * 2^16 the high product
    word is exactly 65533 * X, q = 65533 * X / 2^30 is X / 16385 on each of the four ranges, and (q << 14) | q = 16385 * q. *)
Lemma mod16385_recip : forall X, 0 <= X < 65536 ->
  X + - Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64)
                                              18446744073709551615) 30) 14) 18446744073709551615)
              (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64)
                                18446744073709551615) 30)
  = X mod 16385.
Proof.
  intros X HX.
  rewrite (Z.shiftl_mul_pow2 X 48) by lia. change (2 ^ 48) with 281474976710656.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small (X * 281474976710656)) by lia.
  replace (X * 281474976710656 * 4294770688) with (X * 65533 * 18446744073709551616) by lia.
  rewrite (Z.shiftr_div_pow2 _ 64) by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.div_mul by lia. rewrite (Z.mod_small (X * 65533)) by lia.
  rewrite (Z.shiftr_div_pow2 _ 30) by lia. change (2 ^ 30) with 1073741824.
  destruct (Z.lt_ge_cases X 16385) as [R0|R0]; [| destruct (Z.lt_ge_cases X 32770) as [R1|R1];
    [| destruct (Z.lt_ge_cases X 49155) as [R2|R2]]].
  - assert (Q : X * 65533 / 1073741824 = 0) by (apply Z.div_small; lia). rewrite Q.
    change (Z.lor (Z.shiftl 0 14 mod 18446744073709551616) 0) with 0.
    rewrite (Z.mod_small X 16385) by lia. lia.
  - assert (Q : X * 65533 / 1073741824 = 1) by (symmetry; apply Z.div_unique with (X * 65533 - 1073741824); lia). rewrite Q.
    change (Z.lor (Z.shiftl 1 14 mod 18446744073709551616) 1) with 16385.
    apply Z.mod_unique with 1; lia.
  - assert (Q : X * 65533 / 1073741824 = 2) by (symmetry; apply Z.div_unique with (X * 65533 - 2147483648); lia). rewrite Q.
    change (Z.lor (Z.shiftl 2 14 mod 18446744073709551616) 2) with 32770.
    apply Z.mod_unique with 2; lia.
  - assert (Q : X * 65533 / 1073741824 = 3) by (symmetry; apply Z.div_unique with (X * 65533 - 3221225472); lia). rewrite Q.
    change (Z.lor (Z.shiftl 3 14 mod 18446744073709551616) 3) with 49155.
    apply Z.mod_unique with 3; lia.
Qed.

Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

(** P_zmisc.v:122-128 *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

(* ===================================================================== *)
(** ** ARM 1 on r2: the cut points (symbol plus offset)                    *)
(* ===================================================================== *)
Definition P_C1_ENTRY : Z := (addr! (AddrP.f_target_run + 0xae0)).        (** = P_ARM_ENTRY 1 *)
Definition P_C1_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xb0c)).    (** ra of the jal stage_bytes *)
Definition P_C1_RET_CB : Z := (addr! (AddrP.f_target_run + 0xb14)).       (** ra of the jal compressBound *)
Definition P_C1_U16 : Z := (addr! (AddrP.f_target_run + 0x2540)).         (** the inline u16's first load *)
Definition P_C1_MOD : Z := (addr! (AddrP.f_target_run + 0x2d14)).         (** after `or a0,a5,a0`: the u16 in a0 *)
Definition P_C1_MID : Z := (addr! (AddrP.f_target_run + 0x2d40)).         (** `sd a0,280(sp)`: dlen in a0 *)
Definition P_C1_MID4 : Z := (addr! (AddrP.f_target_run + 0x2d44)).        (** the bgeu after the dlen store *)
Definition P_C1_RET_C : Z := (addr! (AddrP.f_target_run + 0x2df0)).       (** ra of the jal compress *)
Definition P_C1_RET_C2 : Z := (addr! (AddrP.f_target_run + 0x2e08)).      (** ra of the jal compress2 *)
Definition P_C1_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2e24)).    (** ra of the first jal dsl_note *)
Definition P_C1_RET_REP : Z := (addr! (AddrP.f_target_run + 0x2e4c)).     (** ra of the jal dsl_report *)
Definition P_C1_RET_KEEP : Z := (addr! (AddrP.f_target_run + 0x2e60)).    (** ra of the jal keep = `j + 0x2e7c` *)
Definition P_C1_RET_NOTE2 : Z := (addr! (AddrP.f_target_run + 0x2e7c)).   (** ra of the second jal dsl_note = the snez *)
Definition P_C1_FMT : Z := AddrP.a_target_run_66.                          (** "compress lvl=%d in=%lu\n" *)
Definition P_C1_FMT2 : Z := AddrP.a_target_run_67.                         (** "  rc=%d dlen=%lu\n" *)
Definition P_C1_OUT : Z := AddrP.a_target_run_54.                          (** "  out" *)

Lemma P_C1_ENTRY_arm : P_C1_ENTRY = P_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the cursor model's cases (P_compressO_head.v:69-90, unchanged)     *)
(* ===================================================================== *)
Lemma u16_noneC : forall v P, mv_frame_end v <= mv_pc v -> u16_val v P = 0 /\ u16_pc v P = mv_pc v.
Proof.
  intros v P H.
  assert (E : (mv_pc v <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E | progress cbn [fst snd] ]. split; lia.
Qed.
Lemma u16_oneC : forall v P, mv_pc v < mv_frame_end v -> mv_frame_end v <= mv_pc v + 1 ->
  u16_val v P = zbyte_at P (mv_pc v) /\ u16_pc v P = mv_pc v + 1.
Proof.
  intros v P H1 H2.
  assert (E1 : (mv_pc v <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (mv_pc v + 1 <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E1 | rewrite E2 | progress cbn [fst snd] ]. split; lia.
Qed.
Lemma u16_twoC : forall v P, mv_pc v + 1 < mv_frame_end v ->
  u16_val v P = zbyte_at P (mv_pc v) + 256 * zbyte_at P (mv_pc v + 1) /\ u16_pc v P = mv_pc v + 2.
Proof.
  intros v P H.
  assert (E1 : (mv_pc v <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (mv_pc v + 1 <? mv_frame_end v) = true) by (apply Z.ltb_lt; lia).
  unfold u16_val, u16_pc, u16_fun, obyte. repeat first [ rewrite E1 | rewrite E2 | progress cbn [fst snd] ]. split; lia.
Qed.

(* ===================================================================== *)
(** ** the 8-byte store over V's two 4-byte reservoir cells (unchanged)   *)
(* ===================================================================== *)
Lemma rw_cells_recast_midC : forall segs (m : word -> option byte) A pre mid mid' post,
  rw_cells segs m A (pre ++ mid ++ post) -> Cells.cells_wf mid' -> Cells.cells_bytes mid' = Cells.cells_bytes mid ->
  Cells.cells_size mid' = Cells.cells_size mid ->
  rw_cells segs m A (pre ++ mid' ++ post).
Proof.
  intros segs m A pre mid mid' post [[Hwf Hb] Hw] W B S.
  apply Cells.cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply Cells.cells_wf_app in H23. destruct H23 as [H2 H3].
  split; [split|].
  - apply Cells.cells_wf_app. split; [exact H1|]. apply Cells.cells_wf_app. split; [exact W| exact H3].
  - rewrite !Cells.cells_bytes_app in *. rewrite B. exact Hb.
  - rewrite !Cells.cells_size_app in *. rewrite S. exact Hw.
Qed.

Ltac pre_bitsC cs :=
  lazymatch cs with
  | C4 _ :: C4 _ :: (CB 64 _ :: nil) => let T := type of cs in lazymatch T with list ?X => constr:(@nil X) end
  | ?c :: ?rest => let p := pre_bitsC rest in constr:(c :: p)
  end.
Ltac pre_wordC cs :=
  lazymatch cs with
  | C8 _ :: (CB 64 _ :: nil) => let T := type of cs in lazymatch T with list ?X => constr:(@nil X) end
  | ?c :: ?rest => let p := pre_wordC rest in constr:(c :: p)
  end.
Ltac bits_to_cbC V :=
  lazymatch type of V with
  | rw_cells ?s ?m ?A ?cs =>
      let pre := pre_bitsC cs in
      lazymatch cs with
      | context [C4 ?a :: C4 ?b :: (CB 64 ?scr :: nil)] =>
          let V2 := fresh "V2" in
          pose proof (rw_cells_merge s m A pre (C4 a :: C4 b :: nil) (CB 64 scr :: nil) V) as V2;
          cbn [app Cells.cells_size Cells.csize Nat.add] in V2;
          clear V; rename V2 into V
      end
  end.
Ltac word_to_bitsC V :=
  lazymatch type of V with
  | rw_cells ?s ?m ?A ?cs =>
      let pre := pre_wordC cs in
      lazymatch cs with
      | context [C8 ?w :: (CB 64 ?scr :: nil)] =>
          let V2 := fresh "V2" in
          pose proof (rw_cells_recast_midC s m A pre (C8 w :: nil) (C4 (Z_to_bv 64 0) :: C4 (Z_to_bv 64 7) :: nil)
                        (CB 64 scr :: nil) V (conj I (conj I I))
                        ltac:(vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]) ltac:(reflexivity)) as V2;
          cbn [app] in V2; clear V; rename V2 into V
      end
  end.

Section A01Walk.
  (** the shared site (        R3): the callee walk of compressBound (11-15 P_zmisc.compressBound_seg, P_zmisc.v:131) *)
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.

(* ===================================================================== *)
(** ** + 0x0ae0: the two NULL tests, stage_bytes(V, sc_in, 8192, K_RAW)   *)
(* ===================================================================== *)
Lemma oc1_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold P_C1_ENTRY, P_C1_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s11,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j + 0x3acc *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j + 0x3acc *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,520 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(* ===================================================================== *)
(** ** + 0x2d14: the u16 bounded by SC_OUT (the reciprocal of 16385)      *)
(* ===================================================================== *)
Lemma oc1_mod : forall (Q : machine_state -> Prop) (X : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= X < 65536 ->
  (forall (z15 z16 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (X mod 16385)) x11 x12 x13 x14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 X) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MOD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros XR K. unfold P_C1_MOD, P_C1_MID in *.
  (* lui a5 ; sll a6,a0,0x30 ; sll a5 ; mulhu ; srl ; sll ; or ; lui a6 ; sub a0,a0,a5 *)
  do 9 zstep.
  rewrite (mod16385_recip X XR).   (*      symbolic, was mod16385U's enumeration *)
  pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as XM.
  (* addw a6,a6,-1 ; and a0,a0,a6 *)
  do 2 zstep.
  replace (Z.land (X mod 16385) 65535) with (X mod 16385)
    by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; symmetry; apply Z.mod_small; lia).
  exact (K _ _).
Qed.

(* ===================================================================== *)
(** ** + 0x2540: dsl_bounded(SC_OUT)'s u16 inline, then the mod           *)
(* ===================================================================== *)
Lemma oc1_u16 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m0 m -> wmono psegs m0 m ->
  (forall (m' : word -> option byte) (z13 z14 z15 z16 : word),
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (u16_pc v P) ->
     VAT psegs m' (SP + 520) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m0 m' -> wmono psegs m0 m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u16_val v P mod 16385)) x11 x12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_U16) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO MU WM K.
  unfold P_C1_U16 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  (* ld a4 = pc ; ld a3 = fe ; bgeu a4,a3 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: the u16 is 0, the cursor unchanged ===== *)
    br_t B1. try clear B1.
    pose proof (u16_noneC v P GE1) as (UV & UP). rewrite UV, UP in K.
    (* + 0x2cf0: li a0,0 ; bgeu a4,a3 (taken) ; + 0x2564: li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
    zstep. zstep. br_t B2. try clear B2. zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    eapply (oc1_mod _ 0); [lia|]. intros z15 z16.
    eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
    vat_close. eassumption. }
  (* ===== the low byte ===== *)
  br_f B1. try clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* ld a0 = prog ; add a0,a0,a4 ; add a4,a4,1 ; sd a4,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  (* bltu a4,a3 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== no high byte: the u16 = the low byte, the cursor pc + 1 ===== *)
    br_f B2. try clear B2.
    pose proof (u16_oneC v P LT1 GE2) as (UV & UP). rewrite UV, UP, ZB1 in K.
    (* li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
    zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    eapply (oc1_mod _ (bv_unsigned b1)); [lia|]. intros z15 z16.
    eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
    vat_close. eassumption. }
  (* ===== the high byte ===== *)
  br_t B2. try clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u16_twoC v P LT2) as (UV & UP). rewrite UV, UP, ZB1, ZB2 in K.
  (* + 0x2cf8: ld a5 = prog ; add a5,a5,a4 ; add a4,a4,1 ; sd a4,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
  (* lbu a5 ; sll a5,a5,8 ; or a0,a5,a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  zstep. zstep.
  rewrite (u16_of_bytes64U (bv_unsigned b1) (bv_unsigned b2)) by lia.
  eapply (oc1_mod _ (bv_unsigned b1 + 256 * bv_unsigned b2)); [lia|]. intros z15 z16.
  eapply K; [reflexivity | first [reflexivity | f_equal; lia] | | exact PB | eassumption | exact MU | exact WM].
  vat_close.
  first [ eassumption
        | repeat match goal with |- context [?a + 2] => replace (a + 2) with (a + 1 + 1) by lia end; eassumption ].
Qed.

(* ===================================================================== *)
(** ** + 0x0b0c: compressBound, the first flag, the bound or the bounded  *)
(* ===================================================================== *)
(** the first flag's last steps (from + 0x252c: srlw a1,a3,1 ; and a3,a3,1 ; sw a1,1096(sp) ; sw a2,1100(sp) ; bnez a3),
    then: flag clear: the inline u16 (oc1_u16) ; flag set: a0 = min(bound, 16384) ; ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
Ltac flag1_headC byte :=
  zstep; rewrite ?(srliw1_small byte) by lia; zstep; zstep; zstep; zstep.
Ltac flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB F0 :=
  let BT := fresh "BT" in
  br_f BT; try clear BT;
  lazymatch type of K0 with
  | context [VAT _ _ _ (set_pc ?v1 _)] =>
      eapply (oc1_u16 _ _ v1);
        [ exact SP0 | exact SPB | vat_close; eassumption | exact PB | eassumption | exact PRE1 | vmcbn; exact PLO
        | exact MU | exact WM | ];
      let m' := fresh "m'" in let z13 := fresh "z13" in let z14 := fresh "z14" in let z15 := fresh "z15" in
      let z16 := fresh "z16" in let E13 := fresh "E13" in let E14 := fresh "E14" in let V' := fresh "V'" in
      let PB' := fresh "PB'" in let MI' := fresh "MI'" in let MU' := fresh "MU'" in let WM' := fresh "WM'" in
      intros m' z13 z14 z15 z16 E13 E14 V' PB' MI' MU' WM';
      eapply K0; [ exact F0 | reflexivity | first [reflexivity | f_equal; lia] | exact E13 | exact E14 | exact V'
                 | exact PB' | exact MI' | exact MU' | exact WM' ]
  end.
Ltac flag1_1C cb K1 MU WM PB F1 :=
  let BT := fresh "BT" in
  br_t_by BT ltac:(first [ lia | rewrite F1 in *; cbn in *; lia | rewrite F1 in *; discriminate ]); try clear BT;
  (* + 0x256c: lui a3,0x4 ; bltu a0,a3 *)
  zstep; zstep;
  let CL := fresh "CL" in let B5 := fresh "B5" in
  destruct (Z.lt_ge_cases cb 16384) as [CL|CL];
  [ br_t B5; try clear B5;
    (* ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
    zstep; zstep; zstep;
    replace (Z_to_bv 64 cb) with (Z_to_bv 64 (if 16384 <? cb then 16384 else cb))
      by (destruct (Z.ltb_spec 16384 cb); [exfalso; lia| reflexivity])
  | br_f B5; try clear B5;
    (* lui a0,0x4 ; ld a4 = pc ; ld a3 = fe ; j + 0x2d40 *)
    zstep; zstep; zstep; zstep;
    replace (Z_to_bv 64 16384) with (Z_to_bv 64 (if 16384 <? cb then 16384 else cb))
      by (destruct (Z.ltb_spec 16384 cb); [reflexivity| f_equal; lia]) ];
  (eapply K1; [ exact F1 | reflexivity | first [reflexivity | f_equal; lia] | reflexivity | first [reflexivity | f_equal; lia]
              | | exact PB | eassumption | exact MU | exact WM ];
   vat_close; eassumption).

Lemma oc1_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= n < 2^20 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v ->
  (* the flag set: dlen = min(compressBound(n), SC_OUT) *)
  (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 z16 : word),
     flag_val v P = 1 ->
     z11 = Z_to_bv 64 (mv_bits (flag_vmc v P)) -> z12 = Z_to_bv 64 (mv_nbits (flag_vmc v P)) ->
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (mv_pc (flag_vmc v P)) ->
     VAT psegs m' (SP + 520) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9
                      (Z_to_bv 64 (if 16384 <? Deflate.compressBound_m n then 16384 else Deflate.compressBound_m n))
                      z11 z12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  (* the flag clear: dlen = the u16 at the cursor mod 16385 *)
  (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 z16 : word),
     flag_val v P = 0 ->
     z11 = Z_to_bv 64 (mv_bits (flag_vmc v P)) -> z12 = Z_to_bv 64 (mv_nbits (flag_vmc v P)) ->
     z13 = Z_to_bv 64 (mv_frame_end v) -> z14 = Z_to_bv 64 (u16_pc (flag_vmc v P) P) ->
     VAT psegs m' (SP + 520) (set_pc (flag_vmc v P) (u16_pc (flag_vmc v P) P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9
                      (Z_to_bv 64 (u16_val (flag_vmc v P) P mod 16385))
                      z11 z12 z13 z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_C1_MID) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE PLO FOK K1 K0.
  unfold P_C1_RET_STAGE, P_C1_RET_CB, P_C1_MID in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (u8_val_range v P) as BR.
  pose proof (flag_pre_next (SP + 520) v P PRE) as PRE1.
  pose proof (compressBound_small n NR) as [CBE CBR]. clear CBE.
  (* mv s0,a0 ; jal compressBound ; the callee (the site compressBound_seg_r2) ; back at + 0xb14 *)
  zstep. zstep.
  eapply compressBound_seg_r2; [exact NR|]. intros y11 y12 y13.
  rewrite MState.ret_pc_even by (cbn; lia).
  set (cb := Deflate.compressBound_m n) in *.
  vat_open V.
  (* lw a2,1100(sp) ; bnez a2 *)
  zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  - (* ===== the reservoir empty: refill (+ 0x2508) ===== *)
    rewrite N0. br_f B0. try clear B0.
    pose proof (flag1_zeroU v P N0) as (FV & FM). rewrite FV, FM in K0, K1. rewrite FM in PRE1.
    (* j + 0x2508 ; ld a4 = pc ; ld a3 = fe ; bgeu a4,a3 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    + br_f B1. try clear B1.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      assert (EU : u8_val v P = bv_unsigned b)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
      assert (EPC : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC in K0, K1, PRE1.
      (* ld a1 = prog ; add a2,a4,1 ; sd a2,536(sp) ; add a1,a1,a4 ; lbu a3 ; li a2,7 *)
      zstep. zstep. zstep. zstep.
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
      zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB. zstep.
      flag1_headC (bv_unsigned b). destruct (land1_cases (bv_unsigned b)) as [FH0|FH1].
      { flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB FH0. }
      { flag1_1C cb K1 MU WM PB FH1. }
    + (* ===== no byte: the flag is 0, bits = 0, nbits = 7 by ONE 8-byte store; then the u16 is 0 ===== *)
      br_t B1. try clear B1.
      assert (EU0 : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EP0 : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite EU0, EP0 in K0, K1. rewrite ?Z.shiftr_0_l, ?Z.land_0_l in K0, K1.
      (* + 0x2cdc: li a1,0 ; li a2,7 ; sll a0,a2,0x20 *)
      zstep. zstep. zstep.
      bits_to_cbC V.
      (* sd a0,1096(sp) *)
      zstep.
      word_to_bitsC V.
      (* bltu a4,a3 (not taken) ; + 0x2cf0: li a0,0 ; bgeu a4,a3 (taken) ; + 0x2564: li a5,0 ; j + 0x2d10 ; or a0,a5,a0 *)
      zstep. br_f B2. try clear B2. zstep. zstep. br_t B3. try clear B3. zstep. zstep. zstep.
      rewrite ?Z.lor_0_l.
      eapply (oc1_mod _ 0); [lia|]. intros z15 z16.
      lazymatch type of K0 with
      | context [u16_val ?v1 P] =>
          let UV := fresh "UV" in let UP := fresh "UP" in
          pose proof (u16_noneC v1 P ltac:(vmcbn; lia)) as (UV & UP); vmcbn_in UP; rewrite UV, UP in K0
      end.
      eapply K0; [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | exact PB | eassumption | exact MU | exact WM ].
      vat_close. eassumption.
  - (* ===== the reservoir holds bits (+ 0xb20) ===== *)
    br_t B0. try clear B0.
    pose proof (flag1_resU v P NN0) as (FV & FM). rewrite FV, FM in K0, K1. rewrite FM in PRE1.
    (* lw a3,1096(sp) ; addw a2,a2,-1 ; j + 0x252c *)
    zstep. rewrite (sx32_small (mv_bits v)) by lia. zstep. rewrite ?(swrap32_id (mv_nbits v + -1)) by lia. zstep.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1, PRE1 by lia.
    flag1_headC (mv_bits v). destruct (land1_cases (mv_bits v)) as [FH0|FH1].
      { flag1_0C K0 MU WM PB PRE1 PLO SP0 SPB FH0. }
      { flag1_1C cb K1 MU WM PB FH1. }
Qed.

(* ===================================================================== *)
(** ** + 0x2d40: dlen stored, dsl_choice(11), the second flag, the call   *)
(* ===================================================================== *)
Ltac mod11C X :=
  lazymatch goal with
  | |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
      let Fb := (eval pattern X in (Z.land e 255 + -1)) in
      lazymatch Fb with
      | ?f _ =>
          let E11 := fresh "E11" in
          pose proof (zforallb_spec 256 0 (fun x => Z.eqb (f x) (x mod 11 - 1)) ltac:(vm_compute; reflexivity) X
                        ltac:(change (0 + Z.of_nat 256) with 256; lia)) as E11;
          cbv beta in E11; apply Z.eqb_eq in E11; rewrite E11; clear E11
      end
  end.

(** the second flag's last steps and the call (from + 0x2dc8: and a3,a1,1 ; ld a2 = sc_in ; ld a0 = sc_out ; srl a1,a1,1 ;
    sw a1,1096(sp) ; sw a5,1100(sp) ; add a1,sp,280 ; bnez a3 ; then mv a3,s0 ; jal compress, or mv a3,s0 ; mv a4,s1 ;
    jal compress2) *)
Ltac vat_doneC :=
  vat_close;
  first [ eassumption
        | repeat match goal with |- context [?a + 2] => replace (a + 2) with (a + 1 + 1) by lia end; eassumption ].
Ltac flag_tail0C K0 MU WM PB F0 :=
  let BT := fresh "BT" in
  br_f BT; try clear BT; zstep; zstep;
  eapply K0; [exact F0| | exact PB| eassumption| eassumption| exact MU| exact WM];
  vat_doneC.
Ltac flag_tail1C K1 MU WM PB F1 :=
  let BT := fresh "BT" in
  br_t_by BT ltac:(first [ lia | rewrite F1 in *; cbn in *; lia | rewrite F1 in *; discriminate ]); try clear BT;
  zstep; zstep; zstep;
  eapply K1; [exact F1| | exact PB| eassumption| eassumption| exact MU| exact WM];
  vat_doneC.

(** + 0x2d44 (after the dlen store), a byte for dsl_choice(11): oc1_s1b's first branch *)
Lemma oc1_s1b_b : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte)
    (m m1 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m1 (SP + 520) v -> u8ro psegs m1 (mv_prog v) P -> mem_inv psegs m1 -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v -> mv_pc v < mv_frame_end v ->
  rw_cells psegs m1 (SP + 280) [C8 (Z_to_bv 64 D)] ->
  rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m1 -> wmono psegs m m1 ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID4) fc None m1 (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR NR SIR SOR V PB MI PRE PLO FOK LT W1 SI SO MU WM K0 K1.
  unfold P_C1_MID4, P_C1_RET_C, P_C1_RET_C2, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
  (* bgeu a4,a3 *)
  zstep.
  br_f B0. try clear B0.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  assert (EU : u8_val v P = bv_unsigned b)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
  assert (EPC : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  rewrite EU, EPC in K0, K1.
  (* ld a0 = prog ; add a0,a0,a4 ; add a4,a4,1 ; sd a4,536(sp) ; lbu a0 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB.
  (* li a5,117 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; li a6,11 ; mul ; subw ; zext.b s1,a0 ; add s1,s1,-1 *)
  do 13 zstep.
  mod11C (bv_unsigned b).
  (* beqz a2 *)
  zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  + (* the reservoir empty: + 0x2da4 *)
    rewrite N0. br_t B2. try clear B2.
    assert (N0' : mv_nbits (set_pc v (mv_pc v + 1)) = 0) by (vmcbn; exact N0).
    pose proof (flag1_zeroU _ P N0') as (FV & FM). rewrite FV, FM in K0, K1.
    (* li a5,7 ; bgeu a4,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    * br_f B3. try clear B3.
      destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
      assert (EU2 : u8_val (set_pc v (mv_pc v + 1)) P = bv_unsigned b2)
        by (unfold u8_val; vmcbn; replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB2).
      assert (EPC2 : u8_pc (set_pc v (mv_pc v + 1)) = mv_pc v + 2)
        by (unfold u8_pc; vmcbn; replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); lia).
      rewrite EU2, EPC2 in K0, K1.
      (* ld a0 = prog ; add a1,a4,1 ; sd a1,536(sp) ; add a0,a0,a4 ; lbu a1 ; j + 0x2dc8 *)
      zstep. zstep. zstep. zstep.
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
      zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2. zstep.
      do 8 zstep. destruct (land1_cases (bv_unsigned b2)) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
    * br_t B3. try clear B3.
      assert (EU2 : u8_val (set_pc v (mv_pc v + 1)) P = 0)
        by (unfold u8_val; vmcbn; replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC2 : u8_pc (set_pc v (mv_pc v + 1)) = mv_pc v + 1)
        by (unfold u8_pc; vmcbn; replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite EU2, EPC2 in K0, K1.
      (* + 0x2dc4: li a1,0 *)
      zstep.
      do 8 zstep. destruct (land1_cases 0) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
  + (* the reservoir holds bits: + 0x2d94 *)
    br_f B2. try clear B2.
    assert (NN' : mv_nbits (set_pc v (mv_pc v + 1)) <> 0) by (vmcbn; exact NN0).
    pose proof (flag1_resU _ P NN') as (FV & FM). rewrite FV, FM in K0, K1. vmcbn_in K0. vmcbn_in K1.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1 by lia.
    (* add a5,a2,-1 ; j + 0x2dc8 *)
    zstep. zstep.
    do 8 zstep. destruct (land1_cases (mv_bits v)) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
Qed.

(** + 0x2d44 (after the dlen store), no byte for dsl_choice(11): s1 = -1; oc1_s1b's second branch *)
Lemma oc1_s1b_nb : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte)
    (m m1 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m1 (SP + 520) v -> u8ro psegs m1 (mv_prog v) P -> mem_inv psegs m1 -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v -> mv_frame_end v <= mv_pc v ->
  rw_cells psegs m1 (SP + 280) [C8 (Z_to_bv 64 D)] ->
  rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m1 -> wmono psegs m m1 ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID4) fc None m1 (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR NR SIR SOR V PB MI PRE PLO FOK GE W1 SI SO MU WM K0 K1.
  unfold P_C1_MID4, P_C1_RET_C, P_C1_RET_C2, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
  (* bgeu a4,a3 *)
  zstep.
  br_t B0. try clear B0.
  assert (EU0 : u8_val v P = 0)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  assert (EP0 : u8_pc v = mv_pc v)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  rewrite EU0, EP0 in K0, K1. change (0 mod 11 - 1) with (-1) in K0, K1.
  (* li s1,-1 ; bnez a2 *)
  zstep. zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  + (* the reservoir empty: + 0x2da4 ; no byte for the flag either *)
    rewrite N0. br_f B2. try clear B2.
    assert (N0' : mv_nbits (set_pc v (mv_pc v)) = 0) by (vmcbn; exact N0).
    pose proof (flag1_zeroU _ P N0') as (FV & FM). rewrite FV, FM in K0, K1.
    assert (EU2 : u8_val (set_pc v (mv_pc v)) P = 0)
      by (unfold u8_val; vmcbn; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EPC2 : u8_pc (set_pc v (mv_pc v)) = mv_pc v)
      by (unfold u8_pc; vmcbn; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU2, EPC2 in K0, K1.
    (* li a5,7 ; bgeu a4,a3 (taken) ; + 0x2dc4: li a1,0 *)
    zstep. zstep. br_t B3. try clear B3. zstep.
    do 8 zstep. destruct (land1_cases 0) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
  + (* the reservoir holds bits: + 0x2d94 *)
    br_t B2. try clear B2.
    assert (NN' : mv_nbits (set_pc v (mv_pc v)) <> 0) by (vmcbn; exact NN0).
    pose proof (flag1_resU _ P NN') as (FV & FM). rewrite FV, FM in K0, K1. vmcbn_in K0. vmcbn_in K1.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1 by lia.
    (* add a5,a2,-1 ; j + 0x2dc8 *)
    zstep. zstep.
    do 8 zstep. destruct (land1_cases (mv_bits v)) as [FT0|FT1].
      { flag_tail0C K0 MU WM PB FT0. }
      { flag_tail1C K1 MU WM PB FT1. }
Qed.

Lemma oc1_s1b : forall (Q : machine_state -> Prop) (SP D n sin sout : Z) (v : vmc) (P : list byte) (w1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v ->
  rw_cells psegs m (SP + 280) [C8 w1] ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 0 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress) fc None m' (seg_rom psegs))) ->
  (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (forall (m' : word -> option byte) (z15 z16 : word),
     flag_val (set_pc v (u8_pc v)) P = 1 ->
     VAT psegs m' (SP + 520) (flag_vmc (set_pc v (u8_pc v)) P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v P mod 11 - 1))
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 sin) (Z_to_bv 64 n)
                      (Z_to_bv 64 (u8_val v P mod 11 - 1)) z15 z16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_compress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 D) (Z_to_bv 64 (mv_bits v))
                   (Z_to_bv 64 (mv_nbits v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_MID) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR NR SIR SOR V PB MI PRE PLO FOK W1 SI SO K0 K1.
  unfold P_C1_MID in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold PDSL_STATICS in SI, SO.   (* numeric addresses, so the store's transport sees them apart *)
  vat_open V.
  (* sd a0,280(sp) ; then the two branches (     one lemma each) *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - eapply (oc1_s1b_b Q SP D n sin sout v P m). all: first [ eassumption | (vat_close; eassumption) | lia | (match goal with |- ?g => idtac "UNSOLVED-S1B"; idtac g end; fail 1) ].
  - eapply (oc1_s1b_nb Q SP D n sin sout v P m). all: first [ eassumption | (vat_close; eassumption) | lia | (match goal with |- ?g => idtac "UNSOLVED-S1B"; idtac g end; fail 1) ].
Qed.

(* ===================================================================== *)
(** ** back from the library call: the note                               *)
(* ===================================================================== *)
(** + 0x2df0: back from compress (a0 = rc): s2 = rc ; s1 = -1 ; j + 0x2e0c ; the fmt ; a0 = V ; a2 = s1 ; a3 = n ;
    jal dsl_note *)
Lemma oc1_s2c : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 (-1)) (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_C1_FMT) (Z_to_bv 64 (-1)) n x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_C1_RET_C, P_C1_RET_NOTE, P_C1_FMT in *.
  (* mv s2,a0 ; li s1,-1 ; j ; auipc ; add a1 ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** + 0x2e08: back from compress2 (a0 = rc; s1 = the level): s2 = rc ; the fmt ; a0 = V ; a2 = s1 ; a3 = n ; jal dsl_note *)
Lemma oc1_s2c2 : forall (Q : machine_state -> Prop) (SP : Z) (n lvw rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n lvw (Z_to_bv 64 (SP + 520))
                   (Z_to_bv 64 P_C1_FMT) lvw n x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n lvw rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_C1_RET_C2, P_C1_RET_NOTE, P_C1_FMT in *.
  (* mv s2,a0 ; auipc ; add a1 ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2e24: the rc and dlen' tests: the report, or the second note   *)
(* ===================================================================== *)
Lemma oc1_s3 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* rc <> Z_OK or dlen' > SC_OUT: the second note *)
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_C1_FMT2) (Z_to_bv 64 rcz) (Z_to_bv 64 dl) (Z_to_bv 64 dl) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = Z_OK and dlen' <= SC_OUT: the report *)
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520))
                      (Z_to_bv 64 P_C1_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold P_C1_RET_NOTE, P_C1_RET_REP, P_C1_RET_NOTE2, P_C1_OUT, P_C1_FMT2, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a4,280(sp) ; bnez s2 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1.
      (* + 0x2e64: auipc ; add a1 ; add a0,sp,520 ; mv a2,s2 ; mv a3,a4 ; jal dsl_note *)
      do 6 zstep. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nz2 rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    (* + 0x2e64: auipc ; add a1 ; add a0,sp,520 ; mv a2,s2 ; mv a3,a4 ; jal dsl_note *)
    do 6 zstep. apply KF. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x2e4c: keep(V, K_ZBUF, sc_out, dlen')                           *)
(* ===================================================================== *)
Lemma oc1_s4 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_C1_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold P_C1_RET_REP, P_C1_RET_KEEP, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,280(sp) ; add a0,sp,520 ; li a1,2 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2e7c: snez s11,s2 ; j + 0x3acc (and + 0x2e60: j + 0x2e7c)       *)
(* ===================================================================== *)
Lemma oc1_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_C1_RET_NOTE2, P_ACCT in *.
  (* snez s11,s2 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j + 0x3acc *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz2 rcz ltac:(lia) NE) as L.
    change 18446744073709551615 with (Z.ones 64) in *. rewrite Z.land_ones in * by lia.
    pose proof (Z.mod_pos_bound rcz (2^64) ltac:(lia)).
    replace (0 <? rcz mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma oc1_s5k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_C1_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_C1_RET_KEEP in *.
  (* j + 0x2e7c *)
  zstep.
  eapply (oc1_s5 _ rcz); [exact RC| exact K].
Qed.

End A01Walk.
