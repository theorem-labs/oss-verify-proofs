(*                       r2 PLAIN ARM 8, THE FIVE OPERAND READERS AND THE EXTRA FLAG, inlined in target_run,                
   11-15 text D17b/DP/Sp/P_dhdrO_rd.v (dh_p0 .. dh_p4, dh_s5;       ) to the r2 pin, symbol plus offset only. Entered with
   the bit reservoir EMPTY (a2 = nbits = 0):  text = flag ; time = u32 ; os = byte ; xflags = byte ; hcrc = flag ; extra? = flag.
   r2 listing (                            ):
     +0x32d4 beqz a2 (taken) ; +0x32ec ld a1,536(sp) ; ld a0,552(sp) ; li a2,7 ; bgeu a1,a0 -> +0x34fc (li a3,0) ;
             else the byte at prog + pc into a3, pc + 1 stored                                          (dh_p0)
     +0x3500 add s1,s0,16 ; and a5,a3,1 ; srlw a4,a3,1 ; sw a4,1096(sp) ; sw a2,1100(sp) ; sw a5,0(s1) ;
             the four time bytes into a5, a6 (<< 8), a7, t0 (<< 8), each 0 past the frame's end        (dh_p1)
     +0x35a0 or a5,a6,a5 ; or a6,t0,a7 ; sll a6,a6,16 ; or a5,a5,a6 ; sd a5,24(s0) ; the os byte into a5 (dh_p2)
     +0x35d4 sw a5,36(s0) ; the xflags byte into a5                                                     (dh_p3)
     +0x35f8 sw a5,32(s0) ; beqz a2 (7: no) ; addw a5,a2,-1 ; and a4,a4,1 ; srlw a2,a3,2 ; sw a2,1096(sp) ;
             sw a5,1100(sp) ; sw a4,84(s0) ; bnez a5 (6: yes) ; +0x366c addw a0,a5,-1 ; and a1,a2,1 ;
             srl a2,a2,1 ; sw a2,1096(sp) ; sw a0,1100(sp) ; beqz a1 -> +0x372c (no extra field)        (dh_p4)
     +0x3684 the extra field (A8M_xtr) ; +0x372c the name flag, a0 = nbits = 5.
   r2 register roles [11-15]: the block A in s0 [s8], the struct A + 16 in s1 [s0]; V at SPF+520 [536].
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8M_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P8_J0 : Z := (addr! (AddrP.f_target_run + 0x3500)).      (** after the flag byte *)
Definition P8_TJ : Z := (addr! (AddrP.f_target_run + 0x35a0)).      (** the time word's join *)
Definition P8_J5 : Z := (addr! (AddrP.f_target_run + 0x35d4)).      (** after the os byte *)
Definition P8_J6 : Z := (addr! (AddrP.f_target_run + 0x35f8)).      (** after the xflags byte *)
Definition P8_XTR : Z := (addr! (AddrP.f_target_run + 0x3684)).     (** the extra field *)
Definition P8_NMF : Z := (addr! (AddrP.f_target_run + 0x372c)).     (** the name flag *)

(* ===================================================================== *)
(** ** pure facts (P_dhdrO_rd.v, same names)                             *)
(* ===================================================================== *)
Lemma obyte_lt : forall fe (P : list byte) q, q < fe -> obyte fe P q = (zbyte_at P q, q + 1).
Proof. intros fe P q H. unfold obyte. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.
Lemma obyte_ge : forall fe (P : list byte) q, fe <= q -> obyte fe P q = (0, q).
Proof. intros fe P q H. unfold obyte. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity. Qed.

(** the chain of operand bytes from a cursor: read number n (from 0) and the cursor after it *)
Fixpoint obn (fe : Z) (P : list byte) (pc : Z) (n : nat) : Z * Z :=
  match n with O => obyte fe P pc | S k => obyte fe P (snd (obn fe P pc k)) end.

Lemma obn_bounds : forall fe P pc n, pc <= fe -> 0 <= fst (obn fe P pc n) < 256 /\ pc <= snd (obn fe P pc n) <= fe.
Proof.
  intros fe P pc n H. induction n as [|n IH]; cbn [obn].
  - exact (obyte_range fe P pc H).
  - destruct IH as [_ IH]. pose proof (obyte_range fe P (snd (obn fe P pc n)) ltac:(lia)) as [R1 R2]. split; [exact R1| lia].
Qed.

Lemma obn_mono : forall fe P pc n, pc <= fe -> snd (obn fe P pc n) <= snd (obn fe P pc (S n)).
Proof.
  intros fe P pc n H. cbn [obn]. destruct (obn_bounds fe P pc n H) as [_ B].
  pose proof (obyte_range fe P (snd (obn fe P pc n)) ltac:(lia)) as [_ R]. lia.
Qed.

Lemma u8_pre_setpc : forall vA w P q, u8_pre vA w P -> mv_pc w <= q <= mv_frame_end w -> u8_pre vA (set_pc w q) P.
Proof.
  intros vA w P q (WF & AL & VP & VB & PL & LE & FE & PP & SEP) Hq.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. unfold zu64 in R1, R2.
  split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. repeat split; try assumption; lia.
Qed.
Lemma u8_pre_setbits : forall vA w P b n, u8_pre vA w P -> 0 <= b < 2^32 -> 0 <= n < 2^32 -> u8_pre vA (set_bits w b n) P.
Proof.
  intros vA w P b n (WF & AL & VP & VB & PL & LE & FE & PP & SEP) Hb Hn.
  split; [destruct WF; split; cbn; try assumption; unfold zu32 in *; lia|]. cbn. repeat split; assumption.
Qed.

(** the time word's four-byte join, as the stepper leaves it *)
Lemma time_joinO : forall b1 b2 b3 b4, 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 ->
  Z.lor (Z.lor (Z.land (Z.shiftl b2 8) 18446744073709551615) b1)
        (Z.land (Z.shiftl (Z.lor (Z.land (Z.shiftl b4 8) 18446744073709551615) b3) 16) 18446744073709551615)
  = b1 + 256 * b2 + 65536 * (b3 + 256 * b4).
Proof.
  intros b1 b2 b3 b4 H1 H2 H3 H4.
  assert (M : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x).
  { intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. }
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (M (b2 * 2^8)) by lia. rewrite (M (b4 * 2^8)) by lia.
  rewrite (lor_pow2 8 b1 b2) by lia. rewrite (lor_pow2 8 b3 b4) by lia.
  rewrite (M ((b3 + b4 * 2^8) * 2^16)) by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2 16 (b1 + b2 * 2^8) (b3 + b4 * 2^8)) by lia. lia.
Qed.

(** the three flags of one reservoir byte, as the stepper leaves them *)
Lemma res_flagsO : forall b, 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 1)) 18446744073709551615) 1 = Z.land (Z.shiftr b 1) 1
  /\ Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 2)) 18446744073709551615) 1 = Z.land (Z.shiftr b 2) 1
  /\ Z.shiftr (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 2)) 18446744073709551615) 1 = Z.shiftr b 3
  /\ bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 1) = Z.shiftr b 1
  /\ 0 <= Z.land (Z.shiftr b 2) 1 <= 1 /\ 0 <= Z.shiftr b 1 < 256 /\ 0 <= Z.shiftr b 3 < 256.
Proof.
  intros b Hb.
  pose proof (byte_cases
    (fun c => ((((((Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1)) 18446744073709551615) 1 =? Z.land (Z.shiftr c 1) 1)
                && (Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 2)) 18446744073709551615) 1 =? Z.land (Z.shiftr c 2) 1))
                && (Z.shiftr (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 2)) 18446744073709551615) 1 =? Z.shiftr c 3))
                && (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1) =? Z.shiftr c 1))
                && ((0 <=? Z.land (Z.shiftr c 2) 1) && (Z.land (Z.shiftr c 2) 1 <=? 1)))
                && ((0 <=? Z.shiftr c 1) && (Z.shiftr c 1 <? 256)))
                && ((0 <=? Z.shiftr c 3) && (Z.shiftr c 3 <? 256)))%bool
    ltac:(vm_compute; reflexivity) b Hb) as E.
  apply andb_prop in E. destruct E as [E E7]. apply andb_prop in E. destruct E as [E E6]. apply andb_prop in E. destruct E as [E E5].
  apply andb_prop in E. destruct E as [E E4]. apply andb_prop in E. destruct E as [E E3]. apply andb_prop in E. destruct E as [E1 E2].
  apply andb_prop in E5. destruct E5 as [E5a E5b]. apply andb_prop in E6. destruct E6 as [E6a E6b]. apply andb_prop in E7. destruct E7 as [E7a E7b].
  apply Z.eqb_eq in E1, E2, E3, E4. apply Z.leb_le in E5a, E5b, E6a, E7a. apply Z.ltb_lt in E6b, E7b.
  repeat split; assumption.
Qed.

(** the struct's 80 payload bytes as the cells the arm's stores meet: text ; pad ; time ; xflags ; os ; the 44 bytes
    of the three buffers' fields ; hcrc ; done and pad *)
Definition ZC4 : cell := CB 4 (repeat (Z_to_bv 8 0) 4).
Definition ZC8 : cell := CB 8 (repeat (Z_to_bv 8 0) 8).
Definition hdr8 (ctext ctime cxf cos chcrc : cell) : list cell :=
  [ctext; CB 4 (repeat (Z_to_bv 8 0) 4); ctime; cxf; cos; CB 44 (repeat (Z_to_bv 8 0) 44); chcrc; CB 8 (repeat (Z_to_bv 8 0) 8)].
(** the readers' footprint: V's cursor word, V's two reservoir words, the struct *)
Definition dh_W (SP A : Z) : list (Z * Z) :=
  [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)].

(** a branch whose side lia decides *)
Local Ltac auto_br := let B := fresh "B" in first [br_t B; clear B | br_f B; clear B].
(** step until the pc is [p], or a branch lia does not decide *)
Local Ltac run_until p :=
  repeat (tryif (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end) then fail else first [auto_br | zstep]).
(** one operand byte at cursor [q]: ld prog ; add ; add pc ; sd pc ; lbu *)
Local Ltac rd_byte w P q b NB PB RD :=
  zstep; zstep; zstep; zstep;
  pose proof (u8ro_read psegs _ (mv_prog w) P q b (wa (mv_prog w + q)) PB NB ltac:(lia) eq_refl) as RD;
  zstep.

(* ===================================================================== *)
(** ** p0: the flag byte                                                *)
(* ===================================================================== *)
Lemma dh_p0 : forall (Q : machine_state -> Prop) (SP : Z) (w : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) (Z_to_bv 64 7)
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RD0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO K.
  unfold P8_RD0, P8_J0 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* beqz a2 (taken) ; ld a1,536(sp) ; ld a0,552(sp) ; li a2,7 ; bgeu a1,a0 *)
  zstep. auto_br. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x3500 *)
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a3,0 *)
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p1: the text flag's stores, then the four time bytes             *)
(* ===================================================================== *)
Local Ltac p1_fin b0 B0R E1 V HDR PB MU WM K :=
  rewrite (unsigned_lit8 b0 B0R) in V, HDR |- *; rewrite E1 in V;
  eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].

Lemma dh_p1 : forall (Q : machine_state -> Prop) (SP A : Z) (w : vmc) (P : list byte) (b0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= b0 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_bits (set_pc w (snd (obn (mv_frame_end w) P (mv_pc w) 3))) (Z.shiftr b0 1) 7) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 (Z_to_bv 64 (Z.land b0 1))) ZC8 ZC4 ZC4 ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl (fst (obn (mv_frame_end w) P (mv_pc w) 3)) 8)) x6 x7
                      (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (snd (obn (mv_frame_end w) P (mv_pc w) 3)))
                      (Z_to_bv 64 7) (Z_to_bv 64 b0) (Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 b0) 1)))
                      (Z_to_bv 64 (fst (obn (mv_frame_end w) P (mv_pc w) 0)))
                      (Z_to_bv 64 (Z.shiftl (fst (obn (mv_frame_end w) P (mv_pc w) 1)) 8))
                      (Z_to_bv 64 (fst (obn (mv_frame_end w) P (mv_pc w) 2)))
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_TJ) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w)) (Z_to_bv 64 7)
                   (Z_to_bv 64 b0) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP B0R V PB MI PRE PLO PSEP HDR K.
  unfold P8_J0, P8_TJ, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (res_flagsO b0 B0R) as (_ & _ & _ & E1 & _).
  cbn [obn] in K.
  rewrite <- (unsigned_lit8 b0 B0R).
  vat_open V.
  (* add s1,s0,16 ; and a5,a3,1 ; srlw a4,a3,1 ; sw a4,1096(sp) ; sw a2,1100(sp) ; sw a5,0(s1) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT1|GE1].
  2: { (* no time byte *)
    repeat (rewrite (obyte_ge _ P _ GE1) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT1) in K. cbn [fst snd] in K. auto_br.
  destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1). rewrite ZB1 in K.
  rd_byte w P (mv_pc w) b1 NB1 PB RD1.
  zstep.   (* bltu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 1) (mv_frame_end w)) as [LT2|GE2].
  2: { (* one time byte *)
    repeat (rewrite (obyte_ge _ P _ GE2) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT2) in K. cbn [fst snd] in K. replace (mv_pc w + 1 + 1) with (mv_pc w + 2) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2). rewrite ZB2 in K.
  rd_byte w P (mv_pc w + 1) b2 NB2 PB RD2.
  zstep. zstep.   (* sll a6,a6,8 ; bgeu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 2) (mv_frame_end w)) as [LT3|GE3].
  2: { (* two time bytes *)
    repeat (rewrite (obyte_ge _ P _ GE3) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT3) in K. cbn [fst snd] in K. replace (mv_pc w + 2 + 1) with (mv_pc w + 3) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 2) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3). rewrite ZB3 in K.
  rd_byte w P (mv_pc w + 2) b3 NB3 PB RD3.
  zstep.   (* bgeu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 3) (mv_frame_end w)) as [LT4|GE4].
  2: { (* three time bytes *)
    repeat (rewrite (obyte_ge _ P _ GE4) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT4) in K. cbn [fst snd] in K. replace (mv_pc w + 3 + 1) with (mv_pc w + 4) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 3) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4). rewrite ZB4 in K.
  rd_byte w P (mv_pc w + 3) b4 NB4 PB RD4.
  zstep.   (* sll t0,t0,8 *)
  p1_fin b0 B0R E1 V HDR PB MU WM K.
Qed.

(* ===================================================================== *)
(** ** p2: the time word's join and store, then the os byte             *)
(* ===================================================================== *)
Lemma dh_p2 : forall (Q : machine_state -> Prop) (SP A c0 c1 c2 c3 : Z) (w : vmc) (P : list byte) (tx : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x6 x7 x9 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) ZC8 ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte) (y16 : word),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 (Z_to_bv 64 (c0 + 256 * c1 + 65536 * (c2 + 256 * c3)))) ZC4 ZC4 ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl c3 8)) x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) x12 x13 x14
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) y16 (Z_to_bv 64 c2)
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J5) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl c3 8)) x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w))
                   x12 x13 x14 (Z_to_bv 64 c0) (Z_to_bv 64 (Z.shiftl c1 8)) (Z_to_bv 64 c2)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_TJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP C0R C1R C2R C3R V PB MI PRE PLO PSEP HDR K.
  unfold P8_TJ, P8_J5, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite <- (unsigned_lit8 c0 C0R), <- (unsigned_lit8 c1 C1R), <- (unsigned_lit8 c2 C2R), <- (unsigned_lit8 c3 C3R).
  vat_open V.
  (* or a5,a6,a5 ; or a6,t0,a7 ; sll a6,a6,16 ; or a5,a5,a6 ; sd a5,24(s0) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (unsigned_lit8 c0 C0R), (unsigned_lit8 c1 C1R), (unsigned_lit8 c2 C2R), (unsigned_lit8 c3 C3R) in HDR |- *.
  first [ rewrite (time_joinO c0 c1 c2 c3 C0R C1R C2R C3R) in HDR
        | lazymatch type of HDR with ?T => fail 1 "the time word's form is not time_joinO's:" T end ].
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x35d4 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a5,0 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p3: the os byte's store, then the xflags byte                    *)
(* ===================================================================== *)
Lemma dh_p3 : forall (Q : machine_state -> Prop) (SP A c5 : Z) (w : vmc) (P : list byte) (tx tm : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= c5 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 (C4 (Z_to_bv 64 c5)) ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) x12 x13 x14
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J6) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w))
                   x12 x13 x14 (Z_to_bv 64 c5) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP C5R V PB MI PRE PLO PSEP HDR K.
  unfold P8_J5, P8_J6, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite <- (unsigned_lit8 c5 C5R).
  vat_open V.
  (* sw a5,36(s0) ; bgeu a1,a0 *)
  zstep. zstep.
  rewrite (unsigned_lit8 c5 C5R) in HDR |- *.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x35f8 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a5,0 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p4: the xflags byte's store, the hcrc flag and the extra flag    *)
(* ===================================================================== *)
Lemma dh_p4 : forall (Q : machine_state -> Prop) (SP A b0 c6 : Z) (w : vmc) (tx tm osw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= b0 < 256 -> 0 <= c6 < 256 ->
  VAT psegs m (SP + 520) w -> mem_inv psegs m ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 (C4 osw) ZC4) ->
  (* the extra field is there *)
  (forall (m' : word -> option byte) (y11 y12 y14 y15 : word),
     Z.land (Z.shiftr b0 2) 1 <> 0 ->
     VAT psegs m' (SP + 520) (set_bits w (Z.shiftr b0 3) 5) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) (C4 (Z_to_bv 64 c6)) (C4 osw) (C4 (Z_to_bv 64 (Z.land (Z.shiftr b0 1) 1)))) ->
     mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 5) y11 y12 (Z_to_bv 64 b0) y14 y15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XTR) fc None m' (seg_rom psegs))) ->
  (* no extra field *)
  (forall (m' : word -> option byte) (y11 y12 y14 y15 : word),
     Z.land (Z.shiftr b0 2) 1 = 0 ->
     VAT psegs m' (SP + 520) (set_bits w (Z.shiftr b0 3) 5) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) (C4 (Z_to_bv 64 c6)) (C4 osw) (C4 (Z_to_bv 64 (Z.land (Z.shiftr b0 1) 1)))) ->
     mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 5) y11 y12 (Z_to_bv 64 b0) y14 y15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_NMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 (Z_to_bv 64 7) (Z_to_bv 64 b0)
                   (Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 b0) 1))) (Z_to_bv 64 c6) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J6) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP B0R C6R V MI HDR KX KN.
  unfold P8_J6, P8_XTR, P8_NMF, hdr8, ZC4, ZC8, dh_W in *.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (res_flagsO b0 B0R) as (EH & EF & EB & _ & RF & _).
  rewrite <- (unsigned_lit8 b0 B0R), <- (unsigned_lit8 c6 C6R).
  vat_open V.
  (* sw a5,32(s0) ; beqz a2 (7: no) *)
  zstep. zstep. auto_br.
  (* addw a5,a2,-1 ; and a4,a4,1 ; srlw a2,a3,2 ; sw a2,1096(sp) ; sw a5,1100(sp) ; sw a4,84(s0) ; bnez a5 (6: yes) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. auto_br.
  (* +0x366c: addw a0,a5,-1 ; and a1,a2,1 ; srl a2,a2,1 ; sw a2,1096(sp) ; sw a0,1100(sp) ; beqz a1 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (unsigned_lit8 b0 B0R) in V, HDR |- *. rewrite (unsigned_lit8 c6 C6R) in HDR.
  first [ rewrite EH in HDR | lazymatch type of HDR with ?T => fail 1 "the hcrc cell's form is not res_flagsO's:" T end ].
  first [ rewrite EB in V | lazymatch type of V with ?T => fail 1 "the reservoir word's form is not res_flagsO's:" T end ].
  first [ rewrite EF | lazymatch goal with |- ?G => fail 1 "the last branch's form is not res_flagsO's:" G end ].
  destruct (Z.eq_dec (Z.land (Z.shiftr b0 2) 1) 0) as [FZ|FNZ].
  - rewrite FZ. auto_br.
    eapply KN; [exact FZ| vat_close; eassumption| exact HDR| eassumption| exact MU| exact WM].
  - auto_br.
    eapply KX; [exact FNZ| vat_close; eassumption| exact HDR| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** the five pieces as one: +0x32d4 -> the extra field or the name flag *)
(* ===================================================================== *)
Definition dh_ob (v : vmc) (P : list byte) (j : nat) : Z * Z := obn (mv_frame_end v) P (mv_pc v) j.
Definition dh_b0 (v : vmc) (P : list byte) : Z := fst (dh_ob v P 0).
Definition dh_fe (v : vmc) (P : list byte) : Z := Z.land (Z.shiftr (dh_b0 v P) 2) 1.
Definition dh_vmc (v : vmc) (P : list byte) : vmc := set_bits (set_pc v (snd (dh_ob v P 6))) (Z.shiftr (dh_b0 v P) 3) 5.
Definition dh_hdr (v : vmc) (P : list byte) : list cell :=
  hdr8 (C4 (Z_to_bv 64 (Z.land (dh_b0 v P) 1)))
       (C8 (Z_to_bv 64 (fst (dh_ob v P 1) + 256 * fst (dh_ob v P 2) + 65536 * (fst (dh_ob v P 3) + 256 * fst (dh_ob v P 4)))))
       (C4 (Z_to_bv 64 (fst (dh_ob v P 6)))) (C4 (Z_to_bv 64 (fst (dh_ob v P 5))))
       (C4 (Z_to_bv 64 (Z.land (Z.shiftr (dh_b0 v P) 1) 1))).

Lemma dh_s5 : forall (Q : machine_state -> Prop) (SP A : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  (A + 96 <= mv_prog v \/ mv_prog v + mv_prog_len v <= A) ->
  rw_cells psegs m (A + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4) ->
  (* the extra field is there: at +0x3684 *)
  (forall (m' : word -> option byte) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     dh_fe v P <> 0 ->
     VAT psegs m' (SP + 520) (dh_vmc v P) -> rw_cells psegs m' (A + 16) (dh_hdr v P) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 5) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XTR) fc None m' (seg_rom psegs))) ->
  (* no extra field: at the name flag, a0 = nbits = 5 *)
  (forall (m' : word -> option byte) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     dh_fe v P = 0 ->
     VAT psegs m' (SP + 520) (dh_vmc v P) -> rw_cells psegs m' (A + 16) (dh_hdr v P) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 5) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_NMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RD0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP V PB MI PRE PLO PSEP HDR KX KN.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
  set (fe := mv_frame_end v) in *. set (pc := mv_pc v) in *.
  pose proof (obn_bounds fe P pc 0 PCFE) as [B0R Q0R]. pose proof (obn_bounds fe P pc 1 PCFE) as [B1R Q1R].
  pose proof (obn_bounds fe P pc 2 PCFE) as [B2R Q2R]. pose proof (obn_bounds fe P pc 3 PCFE) as [B3R Q3R].
  pose proof (obn_bounds fe P pc 4 PCFE) as [B4R Q4R]. pose proof (obn_bounds fe P pc 5 PCFE) as [B5R Q5R].
  pose proof (obn_bounds fe P pc 6 PCFE) as [B6R Q6R].
  destruct (res_flagsO (fst (obn fe P pc 0)) B0R) as (_ & _ & _ & _ & _ & RS1 & RS3).
  set (w1 := set_pc v (snd (obn fe P pc 0))).
  set (w2 := set_bits (set_pc w1 (snd (obn fe P pc 4))) (Z.shiftr (fst (obn fe P pc 0)) 1) 7).
  set (w3 := set_pc w2 (snd (obn fe P pc 5))).
  set (w4 := set_pc w3 (snd (obn fe P pc 6))).
  pose proof (obn_mono fe P pc 0 PCFE) as M01. pose proof (obn_mono fe P pc 1 PCFE) as M12. pose proof (obn_mono fe P pc 2 PCFE) as M23.
  pose proof (obn_mono fe P pc 3 PCFE) as M34. pose proof (obn_mono fe P pc 4 PCFE) as M45.
  assert (PRE1 : u8_pre (SP + 520) w1 P) by (unfold w1; apply u8_pre_setpc; [exact PRE| exact Q0R]).
  assert (PRE2 : u8_pre (SP + 520) w2 P).
  { unfold w2. apply u8_pre_setbits; [apply u8_pre_setpc; [exact PRE1|]| clear - RS1; lia| clear; lia].
    change (snd (obn fe P pc 0) <= snd (obn fe P pc 4) <= fe). clear - M01 M12 M23 M34 Q4R. lia. }
  assert (PRE3 : u8_pre (SP + 520) w3 P).
  { unfold w3. apply u8_pre_setpc; [exact PRE2|]. change (snd (obn fe P pc 4) <= snd (obn fe P pc 5) <= fe). clear - M45 Q5R. lia. }
  (* p0 *)
  eapply (dh_p0 Q SP v P); [exact SP0| exact SPB| exact V| exact PB| exact MI| exact PRE| exact PLO|].
  intros m1 V1 PB1 MI1 MU1 WM1.
  assert (HDR1 : rw_cells psegs m1 (A + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4)).
  { eapply rw_cells_transport; [exact HDR| exact MU1| exact WM1|]. cbn. lia. }
  (* p1 *)
  eapply (dh_p1 Q SP A w1 P (fst (obn fe P pc 0)));
    [exact SP0| exact SPB| exact A0| exact ASP| exact B0R| exact V1| exact PB1| exact MI1| exact PRE1| exact PLO| exact PSEP| exact HDR1|].
  intros m2 V2 HDR2 PB2 MI2 MU2 WM2.
  (* p2 *)
  eapply (dh_p2 Q SP A (fst (obn fe P pc 1)) (fst (obn fe P pc 2)) (fst (obn fe P pc 3)) (fst (obn fe P pc 4)) w2 P);
    [exact SP0| exact SPB| exact A0| exact ASP| exact B1R| exact B2R| exact B3R| exact B4R| exact V2| exact PB2| exact MI2| exact PRE2
    | exact PLO| exact PSEP| exact HDR2|].
  intros m3 y16 V3 HDR3 PB3 MI3 MU3 WM3.
  (* p3 *)
  eapply (dh_p3 Q SP A (fst (obn fe P pc 5)) w3 P);
    [exact SP0| exact SPB| exact A0| exact ASP| exact B5R| exact V3| exact PB3| exact MI3| exact PRE3| exact PLO| exact PSEP| exact HDR3|].
  intros m4 V4 HDR4 PB4 MI4 MU4 WM4.
  (* p4 *)
  assert (MUa : forall m5, munch (dh_W SP A) m4 m5 -> munch (dh_W SP A) m m5).
  { intros m5 MU5.
    assert (MU1' : munch (dh_W SP A) m m1) by (eapply munch_weaken; [| exact MU1]; unfold sub_fp, dh_W; cbn [outside]; tauto).
    exact (munch_trans _ _ _ _ MU1' (munch_trans _ _ _ _ MU2 (munch_trans _ _ _ _ MU3 (munch_trans _ _ _ _ MU4 MU5)))). }
  assert (WMa : forall m5, wmono psegs m4 m5 -> wmono psegs m m5).
  { intros m5 WM5. exact (wmono_trans psegs _ _ _ WM1 (wmono_trans psegs _ _ _ WM2 (wmono_trans psegs _ _ _ WM3 (wmono_trans psegs _ _ _ WM4 WM5)))). }
  eapply (dh_p4 Q SP A (fst (obn fe P pc 0)) (fst (obn fe P pc 6)) w4);
    [exact SP0| exact SPB| exact A0| exact ASP| exact B0R| exact B6R| exact V4| exact MI4| exact HDR4| |].
  - intros m5 y11 y12 y14 y15 FNZ V5 HDR5 MI5 MU5 WM5.
    assert (PB5 : u8ro psegs m5 (mv_prog v) P).
    { eapply u8ro_transport; [exact PB4| exact MU5|]. unfold dh_W. cbn [disjoint_from]. clear - PLO PSEP PL. lia. }
    eapply KX; [exact FNZ| | exact HDR5| exact PB5| exact MI5| exact (MUa _ MU5)| exact (WMa _ WM5)].
    assert (EV : set_bits w4 (Z.shiftr (fst (obn fe P pc 0)) 3) 5 = dh_vmc v P) by reflexivity.
    rewrite EV in V5. exact V5.
  - intros m5 y11 y12 y14 y15 FZ V5 HDR5 MI5 MU5 WM5.
    assert (PB5 : u8ro psegs m5 (mv_prog v) P).
    { eapply u8ro_transport; [exact PB4| exact MU5|]. unfold dh_W. cbn [disjoint_from]. clear - PLO PSEP PL. lia. }
    eapply KN; [exact FZ| | exact HDR5| exact PB5| exact MI5| exact (MUa _ MU5)| exact (WMa _ WM5)].
    assert (EV : set_bits w4 (Z.shiftr (fst (obn fe P pc 0)) 3) 5 = dh_vmc v P) by reflexivity.
    rewrite EV in V5. exact V5.
Qed.
