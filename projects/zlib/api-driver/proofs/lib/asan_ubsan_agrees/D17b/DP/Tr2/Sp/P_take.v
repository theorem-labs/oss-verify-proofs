(*                        (api r2          PLAIN, lps         ; for       , piece stage_siteP_stmt_r2): D17b/DP/Tr2/Sp/P_take.v = the 11-15 D17b/DP/Sp/P_take.v with the imports retargeted to the r2 vocabulary (Tr2/PSpFrame, Tr2/Sp twins,    ). The r2 plain dsl_take+0x0..+0x8c is the 11-15 code at the same offsets (+0x20 jal dsl_u16, ra +0x24, +0x54, +0x68 empty slice, +0x74 join), so the proof text is unchanged. *)
(* mmap-port             plain dsl_take(V, cap, &out) on b021314 (frame 32, one dsl_u16 call, the 16-bit remainder, the slice
   bounded by the frame end), the P twin of               The model functions take_w / take_vmc are H_take's (image-free;
   candidates for the image-free module); the returned pointer take_ptrP uses plain's "" (AddrP.a_dsl_take_1). Part of the
   plain stage_bytes site (claimed       ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.   (*              the r2 frame (exports VmCells, USpTac) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_mut.   (*              the Tr2/Sp twins (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_TAKE : Z := AddrP.f_dsl_take.
Definition P_EMPTY_STR : Z := AddrP.a_dsl_take_1.     (** the "" plain dsl_take returns past the frame (.rodata) *)

(** after the two operand bytes: pc1 = u16_pc; the slice *)
Definition take_w (v : vmc) (payload : list byte) (cap : Z) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - pc1) else 0.
Definition take_ptrP (v : vmc) (payload : list byte) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then mv_prog v + pc1 else P_EMPTY_STR.
Definition take_vmc (v : vmc) (payload : list byte) (cap : Z) : vmc := set_pc v (u16_pc v payload + take_w v payload cap).

Lemma take_w_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Lemma take_wf : forall v payload cap, vmc_wf v -> 0 <= cap -> mv_pc v <= mv_frame_end v -> vmc_wf (take_vmc v payload cap).
Proof.
  intros v payload cap WF Hc LE. pose proof (take_w_range v payload cap Hc LE) as (A & B & C).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ P]. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  unfold take_vmc. unfold u16_pc in *. set (q := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *. set (w := take_w v payload cap) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.

Lemma take_pre_next : forall vA v payload cap, 0 <= cap -> u8_pre vA v payload -> u8_pre vA (take_vmc v payload cap) payload.
Proof.
  intros vA v payload cap Hc PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (take_w_range v payload cap Hc LE) as (A & B & C). pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ P].
  split; [apply take_wf; assumption|]. unfold take_vmc. cbn. unfold u16_pc in *. repeat split; try assumption; lia.
Qed.

(** [remuw] on small non-negative operands is the plain remainder (H_bounded's) *)
Lemma v_remuw_small' : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_remuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
  rewrite !(Z.mod_small y) by lia. rewrite !(Z.mod_small x) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)). rewrite swrap32_id by lia. reflexivity.
Qed.

(** the specialised 16-bit remainder = v mod (cap + 1) for cap <= 65535 (cap + 1 = 65536: remuw by 0 = the dividend; H_take's) *)
Lemma take_rem : forall u c, 0 <= u < 65536 -> 0 <= c <= 65535 ->
  v_remuw (Z_to_bv 64 (Z.land u 65535)) (Z_to_bv 64 (Z.land (c + 1) 65535)) = Z_to_bv 64 (u mod (c + 1)).
Proof.
  intros u c Hu Hc. change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia. change (2 ^ 16) with 65536.
  rewrite (Z.mod_small u) by lia.
  destruct (Z.eq_dec c 65535) as [->|NE].
  - change ((65535 + 1) mod 65536) with 0. rewrite (Z.mod_small u) by lia.
    unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
    cbn [Z.modulo Z.eqb]. rewrite (Z.mod_small u) by lia. rewrite swrap32_id by lia. reflexivity.
  - rewrite (Z.mod_small (c + 1)) by lia. apply v_remuw_small'; lia.
Qed.

Lemma opnd_of_u8_pre' : forall vA v P, u8_pre vA v P -> opnd_pre vA v P.
Proof. intros vA v P (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. unfold VSIZE in *. repeat split; try assumption; lia. Qed.

Definition P_dsl_take_post (x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (take_ptrP v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (take_vmc v payload cap) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' OA [C8 (Z_to_bv 64 (take_w v payload cap))].

Lemma P_dsl_take_spec : forall (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= cap <= 65535 ->
  rw_cells psegs m OA [C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 32 \/ sp <= OA) ->
  (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
  stk psegs m lo sp -> lo + 32 <= sp -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (P_dsl_take_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_TAKE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO SP8 SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold P_DSL_TAKE.
  (* prologue: addi sp,-32 ; sd ra ; sd s0 ; sd s1 ; sd s2 *)
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0 ; mv s2 ; mv s1 ; jal dsl_u16 *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => set (mq := mx) in * end.
  assert (PB1 : u8ro psegs mq (mv_prog v) payload) by (match goal with H : u8ro psegs mq _ payload |- _ => exact H end).
  assert (MI1 : mem_inv psegs mq) by (match goal with H : mem_inv psegs mq |- _ => exact H end).
  eapply evt_cut; [eapply (P_dsl_u16_spec vA v payload mq); [exact V1| exact PB1| exact MI1| exact (opnd_of_u8_pre' _ _ _ PRE)]|].
  cbv beta. intros ms1 (u11 & u12 & u13 & u14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrP.f_dsl_take + 0x24))) by (cbn; lia).
  change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in V2.
  change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as [U16R PC1R].
  change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload) in U16R.
  change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in PC1R.
  pose proof (take_w_range v payload cap ltac:(lia) PCFE) as (TW0 & TW1 & TW2).
  (* the frame, the out cell and the stack ride across the leaf call *)
  lazymatch goal with H : rw_cells psegs mq (sp + -32) ?cs |- _ =>
    assert (FR2 : rw_cells psegs m2 (sp + -32) cs) by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  lazymatch goal with H : rw_cells psegs mq OA _ |- _ =>
    assert (OC2 : rw_cells psegs m2 OA [C8 junk]) by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  lazymatch goal with H : stk psegs mq lo (sp + -32) |- _ =>
    assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  assert (MUa : munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m2).
  { eapply munch_trans; [match goal with H : munch _ m mq |- _ => exact H end|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
  assert (WMa : wmono psegs m m2) by (eapply wmono_trans; [match goal with H : wmono psegs m mq |- _ => exact H end| exact WM2]).
  clear MU2 WM2.
  vat_open V2.
  (* ld pc1 ; ld fe ; bgeu pc1, fe *)
  zstep. zstep. zstep.
  (* both outcomes reach +0x74 with a0 = take_ptrP, a1 = take_w and V = take_vmc *)
  assert (J : forall (mj : word -> option byte) (y11 y12 y13 y14 y18 : word),
    VAT psegs mj vA (take_vmc v payload cap) -> u8ro psegs mj (mv_prog v) payload -> mem_inv psegs mj ->
    rw_cells psegs mj (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs mj OA [C8 junk] -> stk psegs mj lo (sp + -32) ->
    munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m mj -> wmono psegs m mj ->
    y11 = Z_to_bv 64 (take_w v payload cap) ->
    evt psegs (P_dsl_take_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_dsl_take + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA) (Z_to_bv 64 vA)
               (Z_to_bv 64 (take_ptrP v payload)) y11 y12 y13 y14 x15 x16 x17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_take + 0x74))) fc None mj (seg_rom psegs))).
  { intros mj y11 y12 y13 y14 y18 Vj PBj MIj FRj OCj STj MUj WMj E11. subst y11.
    vat_open Vj.
    destruct OSV as [D1|D1]; destruct OSS as [D2|D2]; destruct OSP as [D3|D3].
    (* sd len, 0(s0) ; ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret *)
    (*                  one sentence per case (the 11-15 text ran the eight cases in one [all:] sentence, 4 s) *)
    1: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    2: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    3: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    4: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    5: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    6: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    7: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    8: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    all: apply evt_done; unfold P_dsl_take_post; do 6 eexists.
    all: split; [reflexivity|].
    all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [vat_close; eassumption|];
         split; [eassumption|]; split; eassumption. }
  destruct (Z.ltb_spec (u16_pc v payload) (mv_frame_end v)) as [LT|GE].
  - br_f B. clear B.
    (* addi s2 ; lui ; addi ; and ; and ; remuw *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite take_rem by lia.
    set (n := u16_val v payload mod (cap + 1)).
    pose proof (Z.mod_pos_bound (u16_val v payload) (cap + 1) ltac:(lia)) as NR. fold n in NR.
    assert (TWE : take_w v payload cap = Z.min n (mv_frame_end v - u16_pc v payload))
      by (unfold take_w; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    assert (TPE : take_ptrP v payload = mv_prog v + u16_pc v payload)
      by (unfold take_ptrP; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    (* sub a1 = fe - pc1 ; bltu a1, n *)
    zstep. zstep.
    (* both lengths reach +0x54 with a1 = take_w *)
    assert (J2 : forall y11 : word, y11 = Z_to_bv 64 (take_w v payload cap) ->
      evt psegs (P_dsl_take_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
        (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_dsl_take + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA) (Z_to_bv 64 vA)
                 (Z_to_bv 64 n) y11 (Z_to_bv 64 (u16_pc v payload)) (Z_to_bv 64 65535) (Z_to_bv 64 (Z.land (cap + 1) 65535)) x15 x16 x17
                 (Z_to_bv 64 (cap + 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrP.f_dsl_take + 0x54))) fc None m2 (seg_rom psegs))).
    { intros y11 E11. subst y11.
      destruct OSV as [D1|D1].
      (* ld prog ; add ptr ; add pc' ; sd pc' ; j +0x74 *)
      all: zstep; zstep; zstep; zstep; zstep.
      all: rewrite <- TPE.
      all: eapply (J _ _ _ _ _ _); [unfold take_vmc; replace (u16_pc v payload + take_w v payload cap) with (take_w v payload cap + u16_pc v payload) by lia;
                                     vat_close; assumption
                                   | assumption| assumption| eassumption| eassumption| eassumption| eassumption| eassumption| reflexivity]. }
    destruct (Z.ltb_spec (mv_frame_end v - u16_pc v payload) n) as [L2|L2].
    + (* the frame end bounds it: a1 stays fe - pc1 *)
      br_t B. clear B. apply J2. rewrite TWE. f_equal. lia.
    + br_f B. clear B. (* mv a1, n *) zstep. apply J2. rewrite TWE. f_equal. lia.
  - (* no bytes left: a1 = 0, a0 = "" *)
    br_t B. clear B.
    assert (TWE : take_w v payload cap = 0) by (unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (TPE : take_ptrP v payload = P_EMPTY_STR) by (unfold take_ptrP; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    (* li a1, 0 ; auipc ; addi *)
    zstep. zstep. zstep.
    (* unit-d Orig r2 (          ,             's              ): the auipc / addi at dsl_take + 0x6c leave a0 = the ""
       string's address, which the step has already folded to a numeral; NO literal is written here: the register is
       matched as P_EMPTY_STR (= AddrP.a_dsl_take_1, the image's own name), so one text is right at every image (r1 wrote
       the immediates -49152 + -1568, which are -1600 at 17b). No `|| idtac`: if the step's value is not the named address,
       the replace finds nothing and FAILS here *)
    replace (Z_to_bv 64 P_EMPTY_STR) with (Z_to_bv 64 (take_ptrP v payload)) by (rewrite TPE; reflexivity).
    eapply (J _ _ _ _ _ _); [unfold take_vmc; rewrite TWE, Z.add_0_r; vat_close; assumption
                            | assumption| assumption| eassumption| eassumption| eassumption| eassumption| eassumption| rewrite TWE; reflexivity].
Qed.
