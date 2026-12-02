(*                          (          ): D17b/DP/Tr2/Sp/P_mut_lib.v = the 11-15 w2 D17b/DP/Sp/P_mut_lib.v with ONE change: the imports D17b.DP.Sp {PSpFrame, P_frame_hdr, P_hclear} -> D17b.DP.Tr2 PSpFrame + D17b.DP.Tr2.Sp {P_frame_hdr, P_hclear}. The r2 plain dsl_hget / dsl_hput are the 11-15 code word for word. Same lemma names (tr_hget_loop, tr_hget, tr_report_loop, tr_report, tr_hput1, tr_hput2). *)
(*                       (G2 ORIG_S): Orig/ edition r0b of                  ,                 issued-build text
   (md5                                 ; inlined design, frame 1344; target_run equal to the original up to relocation,           
                                a56b1ab7). Mechanical part by                          imports to the Orig/ twins;
   every address literal by        scan r3 (60c4311b) or by MEANING (       data-object names 2105bf23). NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr P_hclear.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_HGET : Z := AddrP.f_dsl_hget.
Definition P_HGET_LOOP : Z := (addr! (AddrP.f_dsl_hget + 0x30)).
Definition P_DSL_REPORT : Z := AddrP.f_dsl_report.
Definition P_REPORT_LOOP : Z := (addr! (AddrP.f_dsl_report + 0x24)).
Definition P_DSL_HPUT : Z := AddrP.f_dsl_hput.
Definition P_HPUT_RET : Z := (addr! (AddrP.f_dsl_hput + 0x64)).     (** ra of dsl_hput's [jal dsl_hclear] *)
Definition P_FMT_REPORT : Z := AddrP.a_dsl_report_2.   (** "%s rc=%d n=%lu h=%016llx\n" *)
Definition P_DSL_NOTE' : Z := AddrP.f_dsl_note.     (** = DP/Sp/P_vnote.P_DSL_NOTE (the dsl_note shim), not imported here *)
Definition P_FNV_BASIS_CELL : Z := AddrP.a_dsl_report_1. (** .rodata word holding the FNV basis *)

(* ====================================================================== *)
(** ** the inlined dsl_choice byte: one payload byte if pc < frame_end, else 0 *)
(* ====================================================================== *)
Definition chb (v : vmc) (payload : list byte) : Z := if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition chpc (v : vmc) : Z := if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.
Lemma chb_range : forall v payload, 0 <= chb v payload < 256.
Proof. intros v payload. unfold chb. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

(* ====================================================================== *)
(** ** dsl_hget's circular scan over V's handle triples *)
(* ====================================================================== *)
Definition hkd (e : Z * Z * Z) : Z := fst (fst e).
Definition hpp (e : Z * Z * Z) : Z := snd (fst e).
Definition hnn (e : Z * Z * Z) : Z := snd e.

Fixpoint mscan (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let slot := (start + i) mod 16 in
            if hkd (nth (Z.to_nat slot) hs hzero) =? kind then Some slot else mscan k' (i + 1) start kind hs
  end.

Lemma mscan_range : forall k i start kind hs slot, mscan k i start kind hs = Some slot -> 0 <= slot < 16 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind.
Proof.
  induction k as [|k IH]; intros i start kind hs slot H; cbn [mscan] in H; [discriminate|].
  destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((start + i) mod 16)) hs hzero)) kind) as [E|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia| exact E].
  - eapply IH. exact H.
Qed.

Lemma nth_error_nth' {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the scan loop        -       : x10 = &V.h[0], x11 = kind, x12 = out_n's address, x13 = start + i (unreduced), x14 = 16 - i;
    exits: found (       : loads n and p, stores n, ret) / not found (a0 = 0, ret) *)
Lemma tr_hget_loop : forall (k : nat) (Q : machine_state -> Prop) (hA sA b i kind : Z) (hs : list (Z * Z * Z)) (sold : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegs m hA (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
  rw_cells psegs m sA [C8 sold] -> (sA + 8 <= hA \/ hA + 384 <= sA) -> 0 <= sA -> sA + 8 <= 2^64 -> 0 <= hA -> hA + 384 <= 2^64 ->
  mem_inv psegs m -> 0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
  (* not found *)
  (mscan k i b kind hs = None -> forall (y13 y14 y15 y16 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m (seg_rom psegs))) ->
  (* found *)
  (forall (slot : Z) (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan k i b kind hs = Some slot ->
     let e := nth (Z.to_nat slot) hs hzero in
     rw_cells psegs m' sA [C8 (Z_to_bv 64 (hnn e))] -> munch [(sA, sA + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hpp e)) (Z_to_bv 64 (hnn e)) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hA) (Z_to_bv 64 kind) (Z_to_bv 64 sA) (Z_to_bv 64 (b + i)) (Z_to_bv 64 (Z.of_nat k)) x15 x16
                       x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HGET_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros RW HL HWF SC DJ S0 S8 H0 H8 MI BR I0 IK KP KI KN KF; [lia|].
  unfold P_HGET_LOOP in *.
  pose proof (munch_refl [(sA, sA + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  (* the triple at [slot], opened for the loads; the whole array kept boxed for the recursive call *)
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nth'; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegs m hA (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegs m hA pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
  (* andi slot ; slli ; slli ; sub ; add ; lw kind *)
  zstep. rewrite land15_mod by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (hA + ?e)] =>
    replace (hA + e) with (hA + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)) by lia; lia) end.
  remember (hA + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
  (* beq kd,kind -> found *)
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - br_t Br. clear Br. subst kd.
    (* ld n ; ld p ; sd n -> [sA] ; ret *)
    zstep. zstep. zstep. zstep.
    specialize (KF slot). cbv zeta in KF. rewrite EE in KF. unfold hpp, hnn in KF. cbn [fst snd] in KF.
    eapply KF; [| | exact MU| exact WM| exact MI].
    + cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
    + assumption.
  - br_f Br. clear Br. destruct KEEP as [_ RW]. clear VE.
    (* addiw k-1 ; addi x13+1 ; bne k',0 *)
    zstep. zstep. rewrite (swrap32_id (Z.of_nat (S k) - 1)) by lia. zstep.
    destruct k as [|k'].
    + (* last        not found *)
      br_f Br. clear Br. zstep. zstep.
      eapply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). reflexivity.
    + br_t Br. clear Br.
      replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
      eapply (IH Q hA sA b (i + 1) kind hs sold m F fc); try first [exact RW| exact HL| exact HWF| exact SC| exact DJ| exact MI| lia].
      * intros NF y13 y14 y15 y16. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' m' y13 y14 y15 y16 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

(** dsl_hget(V, kind, &out_n),        : a0 = &V, a1 = kind, a2 = &out_n; the choice byte advances V.pc *)
Lemma tr_hget : forall (Q : machine_state -> Prop) (vA sA kind : Z) (v : vmc) (payload : list byte) (sold : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> AddrP.img_hi <= vA -> vA + 648 <= 2^64 ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= sA ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegs m sA [C8 sold] -> sA + 8 <= vA -> AddrP.img_hi <= sA -> 0 <= kind < 2^31 ->
  let b := chb v payload in let v' := set_pc v (chpc v) in
  (* not found: a0 = 0, V.pc advanced *)
  (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = None ->
     VAT psegs m' vA v' -> rw_cells psegs m' sA [C8 sold] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  (* found: a0 = p, a1 = n, out_n = n *)
  (forall (slot : Z) (m' : word -> option byte) (y13 y14 y15 y16 : word), mscan 16 0 b kind (mv_h v) = Some slot ->
     let e := nth (Z.to_nat slot) (mv_h v) hzero in
     VAT psegs m' vA v' -> rw_cells psegs m' sA [C8 (Z_to_bv 64 (hnn e))] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hpp e)) (Z_to_bv 64 (hnn e)) (Z_to_bv 64 sA) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 sA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HGET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF MI VA VB PB PL PE PCFE FEPL SC DJ SA KI. cbv zeta. intros KN KF. unfold P_DSL_HGET.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24); (sA, sA + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld pc ; ld fe ; bgeu pc,fe *)
  zstep. zstep. zstep.
  (* both paths meet at         with x13 = b, V.pc = chpc *)
  assert (JOIN : forall m1 (y14 y15 : word),
    VAT psegs m1 vA (set_pc v (chpc v)) -> rw_cells psegs m1 sA [C8 sold] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 sA) (Z_to_bv 64 (chb v payload)) y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_dsl_hget + 0x28))) fc None m1 (seg_rom psegs))).
  { intros m1 y14 y15 V1 SC1 MU1 WM1 MI1. pose proof (chb_range v payload) as CBR.
    apply (proj1 (VAT_hsplit psegs m1 vA (set_pc v (chpc v)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    (* addi x10 = &h ; li 16 *)
    zstep. zstep.
    replace (Z_to_bv 64 (chb v payload)) with (Z_to_bv 64 (chb v payload + 0)) by (f_equal; lia).
    eapply (tr_hget_loop 16 Q (vA + 192) sA (chb v payload) 0 kind (mv_h v) sold m1 F fc);
      try first [exact VH| exact HL| exact HWF| exact SC1| exact MI1| lia].
    - intros NF y13 y14' y15' y16. eapply KN; [exact NF| | exact SC1| exact MU1| exact WM1| exact MI1].
      apply (proj2 (VAT_hsplit psegs m1 vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc]. split; [exact VLO| split; [exact VH| exact VHI]].
    - intros slot m' y13 y14' y15' y16 FD e SC' MU' WM' MI'. subst e. eapply KF; [exact FD| | exact SC'| | | exact MI'].
      + apply (proj2 (VAT_hsplit psegs m' vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc].
        split; [| split]; (eapply rw_cells_transport; [eassumption| exact MU'| exact WM'| cbn; rewrite ?hcells_size, ?HL; cbn; lia]).
      + eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. cbn. intros a Ha. tauto.
      + eapply wmono_trans; [exact WM1| exact WM']. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
    (* ld prog ; addi pc+1 ; sd pc ; add ; lbu ; j join *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact SC| exact MU| exact WM| exact MI].
  - br_t Br. clear Br. (* li x13,0 *) zstep.
    eapply JOIN; [| exact SC| apply munch_refl| apply wmono_refl| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

(* ====================================================================== *)
(** ** dsl_report: FNV over p[0..n), then the tail jump into the dsl_note shim *)
(* ====================================================================== *)
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_mul' : forall h b, (Z_to_bv 64 (Z.lxor h b * 1099511628211) : word) = Z_to_bv 64 (DslBytes.fnv_step h b).
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. unfold DslBytes.fnv_prime. rewrite Z.mul_comm. symmetry. apply Z_to_bv_mod64. Qed.
Lemma fnv_step_range'' : forall h b, 0 <= DslBytes.fnv_step h b < 2^64.
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

(** the loop        -       : x13 walks the bytes at A, x11 = end, x15 accumulates, x17 = prime, x5 scratch; falls to         *)
Lemma tr_report_loop : forall (post pre : list Z) (Q : machine_state -> Prop) (A E h C : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  u8ro psegs m A (F_fmt_fp_lib.zb (pre ++ post)) -> Forall (fun c => 0 <= c < 256) (pre ++ post) -> post <> [] ->
  E = A + zlength (pre ++ post) -> 0 <= A -> E < 2^64 -> 0 <= h < 2^64 -> C = A + zlength pre ->
  (forall y5 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 (Z_to_bv 64 E) x12 (Z_to_bv 64 E) x14 (Z_to_bv 64 (DslBytes.fnv_fold h post)) x16 (Z_to_bv 64 1099511628211)
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_report + 0x38))) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 E) x12 (Z_to_bv 64 C) x14 (Z_to_bv 64 h) x16 (Z_to_bv 64 1099511628211)
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_REPORT_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction post as [|b post IH]; intros pre Q A E h C m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    PB BY NE EE A0 EB HR EC K; [exfalso; apply NE; reflexivity|]. unfold P_REPORT_LOOP in *. subst C.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold F_fmt_fp_lib.zb in PBB. rewrite length_map in PBB.
  assert (BYb : 0 <= b < 256) by (apply Forall_app in BY; destruct BY as [_ BY2]; apply Forall_cons_iff in BY2; tauto).
  assert (LEN : zlength (pre ++ b :: post) = zlength pre + 1 + zlength post) by (unfold zlength; rewrite length_app; cbn [length]; lia).
  pose proof (zlength_nonneg' pre) as LP. pose proof (zlength_nonneg' post) as LQ.
  assert (NB : nth_error (F_fmt_fp_lib.zb (pre ++ b :: post)) (Z.to_nat (zlength pre)) = Some (Z_to_bv 8 b : byte)).
  { unfold F_fmt_fp_lib.zb. rewrite nth_error_map. unfold zlength. rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  pose proof (u8ro_read psegs _ A (F_fmt_fp_lib.zb (pre ++ b :: post)) (zlength pre) (Z_to_bv 8 b) (wa (A + zlength pre)) PB NB ltac:(lia) eq_refl) as RD0.
  (* lbu ; addi ; xor ; mul ; bne *)
  zstep. cbn beta. rewrite (unsigned_lit8' b) by lia.
  zstep. zstep. zstep. rewrite fnv_step_mul'. pose proof (fnv_step_range'' h b) as HR1.
  zstep.
  destruct post as [|b' post'].
  - replace (zlength (@nil Z)) with 0 in * by reflexivity.
    br_f_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; lia). clear Br. cbn [DslBytes.fnv_fold fold_left] in K. replace (A + zlength pre + 1) with E by lia. apply K.
  - br_t_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; pose proof (zlength_nonneg' post'); unfold zlength in *; cbn [Datatypes.length] in *; lia). clear Br.
    rewrite ?land_ones64', ?Z.mod_small by lia.
    eapply (IH (pre ++ [b])); try first [exact A0| exact EB| exact HR1| discriminate].
    + rewrite <- app_assoc. cbn [app]. exact PB.
    + rewrite <- app_assoc. cbn [app]. exact BY.
    + rewrite <- app_assoc. cbn [app]. exact EE.
    + unfold zlength. rewrite length_app. cbn [length]. lia.
    + intros y5. cbn [DslBytes.fnv_fold fold_left] in K. apply K.
Qed.

(** dsl_report(V, what, rc, p, n),         -> the dsl_note shim with (fmt_report, what, rc, n, fnv64 p[0..n)) *)
Lemma tr_report : forall (Q : machine_state -> Prop) (vA wA rcv pA : Z) (bs : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  u8ro psegs m pA (F_fmt_fp_lib.zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 <= pA -> pA + zlength bs < 2^64 -> 0 <= rcv < 2^64 -> mem_inv psegs m ->
  (forall y5 y17 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_REPORT) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 (zlength bs))
                          (Z_to_bv 64 (DslBytes.fnv64 bs)) (Z_to_bv 64 rcv) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_NOTE') fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 pA) (Z_to_bv 64 (zlength bs)) x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PB BY A0 AB RB MI K. unfold P_DSL_REPORT, P_DSL_NOTE', P_FMT_REPORT in *.
  pose proof (zlength_nonneg' bs) as LB.
  (* mv x16,a2 ; mv a2,a1 ; auipc x15 ; beqz n *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength bs) 0) as [Z0|NZ].
  - br_t Br. clear Br. (* ld basis ; auipc ; addi fmt ; mv a3,x16 ; j shim *)
    zstep. zstep. zstep. zstep. zstep.
    assert (E : bs = []) by (destruct bs; [reflexivity| unfold zlength in Z0; cbn in Z0; lia]). subst bs.
    change (DslBytes.fnv64 []) with 1469598103934665603 in K. apply K.
  - br_f Br. clear Br.
    (* add end ; ld basis ; li ; slli ; addi prime *)
    zstep. zstep. zstep. zstep. zstep.
    eapply (tr_report_loop bs [] Q pA (pA + zlength bs) 1469598103934665603 pA m F fc); try first [exact PB| exact BY| lia| reflexivity].
    + intros E. subst bs. apply NZ. reflexivity.
    + unfold zlength. cbn [length app]. lia.
    + intros y5. (* j         ; auipc ; addi fmt ; mv a3,x16 ; j shim *) zstep. zstep. zstep. zstep. zstep.
      unfold DslBytes.fnv64. change DslBytes.fnv_basis with 1469598103934665603. apply K.
Qed.

(* ====================================================================== *)
(** ** dsl_hput(V, kind, p, n),        : part 1 = prologue + inlined dsl_choice(16) + [jal dsl_hclear] *)
(* ====================================================================== *)
(** the callee frame (48 bytes at sp-48): s4 s3 s2 s1 s0 ra *)
Definition hput_frame (x20 x19 x18 x9 x8 x1 : word) : list cell := [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Lemma tr_hput1 : forall (Q : machine_state -> Prop) (sp vA lo kind p n : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> sp + 48 <= vA -> vA + 648 <= 2^64 -> sp mod 16 = 0 ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= lo ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  stk psegs m lo sp -> AddrP.img_hi <= lo -> lo + 48 <= sp ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 ->
  let slot := chb v payload mod 16 in let v' := set_pc v (chpc v) in
  (forall (m' : word -> option byte) (y12 : word),
     VAT psegs m' vA v' -> rw_cells psegs m' (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegs m' lo (sp - 48) ->
     munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 vA) (Z_to_bv 64 slot) y12
                          (Z_to_bv 64 n) x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_DSL_HCLEAR) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF MI SV VB SP16 PB PL PLO PCFE FEPL ST LO0 LO KI PR NR. cbv zeta. intros K.
  unfold P_DSL_HPUT, P_HPUT_RET, P_DSL_HCLEAR in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (chb_range v payload) as CBR.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* addi sp,-48 ; sd ra ; sd s0 ; sd s1 ; sd s2 ; sd s3 ; sd s4 *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
  (* mv s0,a3 ; mv s1,a2 ; mv s2,a0 ; ld pc ; ld fe ; mv s3,a1 ; bgeu pc,fe *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  assert (JOIN : forall mj (y10 y11 y12 : word),
    VAT psegs mj vA (set_pc v (chpc v)) -> rw_cells psegs mj (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegs mj lo (sp - 48) ->
    munch [(vA + 16, vA + 24); (sp - 48, sp)] m mj -> wmono psegs m mj -> mem_inv psegs mj ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) y10 y11 y12
                          (Z_to_bv 64 n) x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 (chb v payload mod 16)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_dsl_hput + 0x58))) fc None mj (seg_rom psegs))).
  { intros mj y10 y11 y12 V1 FR1 ST1 MU1 WM1 MI1. (* mv a0,s2 ; mv a1,s4 ; jal hclear *) zstep. zstep. zstep.
    eapply K; [exact V1| exact FR1| exact ST1| exact MU1| exact WM1| exact MI1]. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
    (* ld prog ; addi pc+1 ; sd pc ; add ; lbu ; andi 15 ; j *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep. rewrite land15_mod by (apply zbyte_at_range). zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact FR| exact ST| exact MU| exact WM| exact MI].
  - br_t Br. clear Br. (* li s4,0 *) zstep.
    change (Z_to_bv 64 0) with (Z_to_bv 64 (0 mod 16) : word).
    eapply JOIN; [| exact FR| exact ST| exact MU| exact WM| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

(* ====================================================================== *)
(** ** dsl_hput part 2,         (back from dsl_hclear / the destructor): h[slot] = (kind, p, n); restore; ret *)
(* ====================================================================== *)
Lemma set_nth_split' {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Lemma tr_hput2 : forall (Q : machine_state -> Prop) (sq vA lo kind p n slot : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra s0 s1 s2 s3 s4 : word) (x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> sq + 96 <= vA -> vA + 648 <= 2^64 ->
  rw_cells psegs m sq (hput_frame s4 s3 s2 s1 s0 ra) -> stk psegs m lo sq -> AddrP.img_hi <= lo -> lo <= sq ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 -> 0 <= slot < 16 ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n))) -> stk psegs m' lo (sq + 48) ->
     munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR ra (Z_to_bv 64 (sq + 48)) x3 x4 x5 x6 x7 s0 s1 y10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 sq) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HPUT_RET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF MI SV VB FR ST LO0 LO KI PR NR SR K. unfold P_HPUT_RET in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* open the handle array at [slot] *)
  apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split (mv_h v) (Z.to_nat slot) (nth (Z.to_nat slot) (mv_h v) hzero) ltac:(apply nth_error_nth'; lia)) as (pre & post & EHS & LPRE).
  rewrite EHS in VH. apply (proj1 (hcells_split3 psegs m (vA + 192) pre _ post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE, VH2 by lia.
  destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p0] n0] eqn:EE. unfold hcell in VE.
  remember (vA + 24 * slot) as hB eqn:EhB.
  replace (vA + 192 + 24 * slot) with (hB + 192) in VE, MU by lia.
  replace (vA + 192 + 24 * slot + 24) with (hB + 192 + 24) in MU by lia.
  (* slli ; slli ; sub ; add -> x10 = vA + 24*slot *)
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (vA + ?e)] =>
    replace (vA + e) with hB by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
  (* sw kind ; sd p ; sd n  -- every other chunk boxed *)
  pose proof (conj VLO (conj VH1 (conj VH2 (conj VHI FR)))) as KEEP. clear VLO VH1 VH2 VHI FR.
  zstep. zstep. zstep.
  destruct KEEP as (VLO & VH1 & VH2 & VHI & FR).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (FR' : rw_cells psegs mx sq (hput_frame s4 s3 s2 s1 s0 ra)) by (eapply rw_cells_transport; [exact FR| exact MU| exact WM| cbn; lia]);
    assert (V' : VAT psegs mx vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n)))) end.
  { assert (HC : set_nth (Z.to_nat slot) (mv_h v) (kind, p, n) = pre ++ (kind, p, n) :: post).
    { rewrite set_nth_split' by lia. rewrite EHS at 1. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn]. rewrite app_nil_r.
      rewrite EHS. rewrite skipn_app, LPRE. replace (S (Z.to_nat slot) - Z.to_nat slot)%nat with 1%nat by lia.
      rewrite (skipn_all2 pre) by lia. reflexivity. }
    assert (HCL : length (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n)) = NHANDLES) by (rewrite length_set_nth; unfold NHANDLES; lia).
    apply (proj2 (VAT_hsplit psegs _ vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n))) HCL)).
    cbn [mv_h set_h]. rewrite HC.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, p, n) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell. replace (vA + 192 + 24 * slot) with (hB + 192) by lia. assumption.
      + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
  clear FR. rename FR' into FR.
  (* ld ra s0 s1 s2 s3 s4 ; addi sp,48 ; ret *)
  unfold hput_frame in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (sq + 48). zstep.
  replace (hB + 192) with (vA + 192 + 24 * slot) in MU by lia. replace (hB + 192 + 24) with (vA + 192 + 24 * slot + 24) in MU by lia.
  eapply K; [exact V'| exact ST| exact MU| exact WM| exact MI].
Qed.
