(*                     (api r2          PLAIN, lps         ): ARM 18 (OP_INF_HEADER) on r2, the machine pieces of THE TAIL:
   the header's fields, inflateGetHeader, the header line, the ihdr record and the way out.                 11-15 text
   D17b/DP/Sp/P_infhdrO_tl.v (              ) with the r2 offsets, frame and registers:
     +0x38d4 add s2,s1,16 (the gz_header) ; emax / nmax / cmax := the mod, or 0 where the buffer is NULL
             (seqz ; add -1 ; and, three times, into s3 / s4 / s5) ; sd a3,40(s1) (extra) ; sw s3,52(s1) (extra_max) ;
             sd s10,56(s1) (name) ; sw s4,64(s1) (name_max) ; sd s6,72(s1) (comment) ; sw s5,80(s1) (comm_max) ;
             mv a0,s0 ; mv a1,s2 ; mv s1,a3 ; jal inflateGetHeader                                          (oih_s11)
     +0x3924 mv s0,a0 (rc) ; lbu a0,280(sp) ; add a2,a0,-64 (WB_OF hn) ; a1 := the format ; a0 := V (sp + 520) ;
             a3..a6 := emax, nmax, cmax, rc ; jal dsl_note                                                (oih_s12)
     +0x3950 beqz s0 ; [rc <> 0: li s11,1 ; ld s10,80(sp) ; ld s6,208(sp) ; ld s8,256(sp)] ;
             [rc = 0: li s11,0 ; ld s8,256(sp) (the statics) ; the ihdr record at statics + 40 .. + 88 ;
             ld s10,80(sp) ; ld s6,208(sp)] ; +0x3964 li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc      (oih_s13)
   r2 changes against 11-15: the block in s1 and the header in s2 (11-15: s4 / s1), emax / nmax / cmax in s3 / s4 / s5
   (11-15: s2 / s3 / s5), the extra buffer moved to s1 (11-15: s4), hn at sp + 280 (11-15: sp + 296), V at sp + 520; the
   way out restores the r2 loop file s10 = cfg_len (band SPF+80), s6 = cfg (band SPF+208), s8 = statics (band SPF+256),
   s5 = 1, s4 = SPF+712, s3 = the op (spill SPF+264), to +0x3acc (11-15: s6 / s8 / s5 to +0x3c84).
   CellBridge (11-15 Lib) is not built for r2: its 4-line pure lemma le8_Z_to_bv is restated (   ) with its proof.
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem MState Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac brtIHt := let B := fresh "BR" in br_t B; clear B.
Ltac brfIHt := let B := fresh "BR" in br_f B; clear B.
(** the ihdr record of the statics: PDSL_STATICS + 40 = AddrP.d_ihdr, 48 bytes (a numeral: zstep finds a store's cell by
    a numeral base) *)
Notation IH_REC := (AddrP.d_ihdr) (only parsing).
Lemma IH_REC_statics : IH_REC = PDSL_STATICS + 40.
Proof. unfold PDSL_STATICS. vm_compute. reflexivity. Qed.

(** the 80-byte gz_header at H + 16 field by field (zlib.h's layout): text, pad, time, xflags, os, extra, extra_len,
    extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad; the arm writes only the three buffer pointers and
    their maxima (11-15 P_infhdrO_tl.hcellsIH, unchanged) *)
Definition hcellsIH (pe emx pn nmx pc cmx : Z) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 emx); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 nmx);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4)].

(** dsl_zalloc's zeroed 80 bytes as the fields *)
Lemma hcells_zeroIH : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] -> rw_cells psegs m p (hcellsIH 0 0 0 0 0 0).
Proof.
  intros m p H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - unfold hcellsIH. cbn. repeat split; reflexivity.
  - unfold hcellsIH. cbn [cells_bytes cbytes]. rewrite !le8_zero, !le4_zero. cbn [repeat app]. reflexivity.
Qed.

(** `seqz a0,r ; add a0,a0,-1 ; and d,a0,s` as zstep leaves it, = (r = 0 ? 0 : s) *)
Ltac selIH :=
  lazymatch goal with |- _ = (if ?p =? 0 then 0 else ?e) =>
    destruct (Z.eqb_spec p 0) as [PZ|PZ];
    [ subst p | ];
    repeat match goal with |- context [?a <? ?b] =>
      first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ] end;
    repeat match goal with |- context [?a =? ?b] =>
      first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ] end;
    cbn [Z.b2z];
    try (change (1 + -1) with 0); try (change (0 + -1) with (-1));
    rewrite ?Z.land_0_l, ?Z.land_0_r, ?Z.land_m1_l, ?Z.land_m1_r;
    rewrite ?(Z.land_comm 18446744073709551615), ?land_ones64_IH by lia;
    rewrite ?Z.land_0_l, ?Z.land_0_r, ?Z.land_m1_l, ?Z.land_m1_r;
    try reflexivity;
    match goal with |- ?g => idtac "selIH: no form matched in" g end; fail
  end.

(** +0x38d4: the header's fields ; inflateGetHeader(strm, H + 16). [pe] / [pn] / [pc] = the three buffers (0 = none),
    [em] / [nm] / [cm] their mods; what is stored as each maximum is the mod where the buffer is live, else 0. *)
Lemma oih_s11 : forall (Q : machine_state -> Prop) (SP H pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x18 x19 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= H -> H + 96 <= 2^64 -> 0 <= pv < 2^64 ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^64 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (H + 16) [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegs m' (H + 16) (hcellsIH pe emx pn nmx pc cmx) ->
     munch [(H + 16, H + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_GH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 pe)
                      (Z_to_bv 64 pv) (Z_to_bv 64 (H + 16)) x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      (Z_to_bv 64 (H + 16)) (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) (Z_to_bv 64 pc) x23 (Z_to_bv 64 nm) x25
                      (Z_to_bv 64 pn) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_inflateGetHeader) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 H) x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 em) (Z_to_bv 64 cm) (Z_to_bv 64 pc) x23 (Z_to_bv 64 nm) x25
                   (Z_to_bv 64 pn) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_FILL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB PVR PER PNR PCR EMR NMR CMR MI HZ K.
  unfold P_IH_FILL, P_IH_RET_GH in *.
  pose proof (hcells_zeroIH _ _ HZ) as HC. clear HZ. unfold hcellsIH in HC.
  pose proof (munch_refl [(H + 16, H + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add s2,s1,16 ; seqz a0,a3 ; add a0,a0,-1 ; and s3,a0,s4 ; seqz a0,s10 ; add a0,a0,-1 ; and s4,a0,s8 ;
     seqz a0,s6 ; add a0,a0,-1 ; and s5,a0,s5 *)
  do 10 zstep.
  (* sd a3,40(s1) ; sw s3,52(s1) ; sd s10,56(s1) ; sw s4,64(s1) ; sd s6,72(s1) ; sw s5,80(s1) *)
  do 6 zstep.
  (* mv a0,s0 ; mv a1,s2 ; mv s1,a3 ; jal inflateGetHeader *)
  do 4 zstep.
  eapply K; [selIH| selIH| selIH| unfold hcellsIH; eassumption| exact MU| exact WM| eassumption].
Qed.

(** CellBridge.le8_Z_to_bv (11-15 Lib/CellBridge.v:76), restated by     with its proof *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

(** lbu of the low byte of a C8 cell (11-15 P_infhdrO_tl.rw_cells_C8_loIH) *)
Lemma rw_cells_C8_loIH : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

(** lbu ; add -64 (a 64-bit add: no wrap) = WB_OF hn *)
Lemma wb_of_add64IH : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.

(** +0x3924: back from inflateGetHeader (a0 = rc): s0 := rc ; the header line's arguments (a2 = WB_OF hn from the byte
    at sp + 280, a3 = emax, a4 = nmax, a5 = cmax, a6 = rc) ; jal dsl_note *)
Lemma oih_s12 : forall (Q : machine_state -> Prop) (SP hnv emx nmx cmx : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_IH_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 emx)
                   (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) rc x17
                   x18 (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_GH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB EXR NXR CXR HN K.
  unfold P_IH_RET_GH, P_IH_RET_NOTE, P_IH_FMT in *.
  (* mv s0,a0 *)
  zstep.
  (* lbu a0,280(sp) *)
  pose proof (rw_cells_C8_loIH _ _ _ HN) as HN1. zstep. clear HN1.
  (* add a2,a0,-64 ; auipc a0 ; add a1 = the format ; add a0,sp,520 ; mv a3,s3 ; mv a4,s4 ; mv a5,s5 ; mv a6,s0 ;
     jal dsl_note *)
  do 9 zstep.
  rewrite wb_of_add64IH.
  exact K.
Qed.

(** +0x3950: back from the header line: rc = 0: s11 := 0 and the ihdr record (the header, the three buffers, their
    maxima, 0) at statics + 40 ; rc <> 0: s11 := 1. Then the r2 loop file again: s10 := cfg_len (band SPF+80),
    s6 := cfg (band SPF+208), s8 := the statics (band SPF+256), s5 := 1, s4 := sp + 712, s3 := the spill at sp + 264 ;
    j +0x3acc *)
Lemma oih_s13 : forall (Q : machine_state -> Prop) (SP hp pe pn pc emx nmx cmx cl cfg : Z)
    (rc w264 w40 w48 w56 w64 w72 w76 w80 w84 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= hp < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  mem_inv psegs m ->
  rw_cells psegs m (SP + 80) [C8 (Z_to_bv 64 cl)] -> rw_cells psegs m (SP + 208) [C8 (Z_to_bv 64 cfg)] ->
  rw_cells psegs m (SP + 256) [C8 (Z_to_bv 64 PDSL_STATICS)] -> rw_cells psegs m (SP + 264) [C8 w264] ->
  rw_cells psegs m IH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84] ->
  (* exit E: rc <> 0: s11 = 1, no record *)
  (bv_unsigned rc <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc (Z_to_bv 64 pe) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 hp) w264 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) x23 (Z_to_bv 64 PDSL_STATICS)
                      x25 (Z_to_bv 64 cl) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit O: rc = 0: the ihdr record, s11 = 0 *)
  (forall (m' : word -> option byte), bv_unsigned rc = 0 ->
     rw_cells psegs m' IH_REC [C8 (Z_to_bv 64 hp); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                            C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
     munch [(IH_REC, IH_REC + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc (Z_to_bv 64 pe) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 hp) w264 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) x23 (Z_to_bv 64 PDSL_STATICS)
                      x25 (Z_to_bv 64 cl) (Z_to_bv 64 0) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc (Z_to_bv 64 pe) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 hp) (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) (Z_to_bv 64 pc) x23 x24 x25
                   (Z_to_bv 64 pn) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HPR PER PNR PCR EXR NXR CXR MI BCL BCF BST S264 IH KE KO.
  unfold P_IH_RET_NOTE, P_ACCT, PDSL_STATICS in *.
  pose proof (munch_refl [(IH_REC, IH_REC + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz s0 *)
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { brfIHt.
       (* li s11,1 ; ld s10,80(sp) ; ld s6,208(sp) ; ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
       do 8 zstep.
       apply KE. exact RN. }
  brtIHt.
  (* li s11,0 ; ld s8,256(sp) ; sd s2,40(s8) ; sd s1,48(s8) ; sd s10,56(s8) ; sd s6,64(s8) ; sw s3,72(s8) ;
     sw s4,76(s8) ; sw s5,80(s8) ; sw zero,84(s8) ; ld s10,80(sp) ; ld s6,208(sp) ; j +0x3964 ; li s5,1 ;
     add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
  do 17 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.
