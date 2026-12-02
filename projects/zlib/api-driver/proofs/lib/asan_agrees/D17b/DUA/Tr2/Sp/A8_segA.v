(*                      (          , row A_A08,                     ; api r2         , ASan pin =                            ):
   THE r2 PORT of D17b/DUA/Tr2/Sp/A8_segA.v, THE SEGMENTS OF ARM 8 (dsl.c OP_DEF_HEADER, inlined in target_run) on the r2
   ASan pin. Symbol plus offset only.
   ROUTE: the 11-15 Orig/DUA/Sp/A8_segA.v r2 (      ), through           's relabel e7 (        , the same text in e8 and e9).
   The relabel maps only anchor rows; r2's code differs, so every lemma here is re-walked at the r2 instructions
   (          dis/target_run_asan_r2.dis, the alignment               ,                ). The lemma names and their
   order are the 11-15 ones; the statements change only by the r2 registers, frame slots and code points:
   - registers (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6): sp = s1 = S1 ; V in s10 (11-15: s11) ;
     the arm's rc in s8 (11-15: s6) ; the stream in s3 (11-15: s8) ; "was the stream reset" in a3, kept in the frame
     slot 248 across the header's malloc (11-15: s9) ; the header node in s5 (11-15: s2) ; the shadow base stays in s6
     (ArmStmtA.arm_regsA; 11-15 loaded it from the frame slot 512 at every use).
   - frame slots (ArmStmtA.aflo_cells): 192 = V + 208 (&V.h[0].n; 11-15: 176), 264 = the live cap constant A_ZCAP_80,
     496 = V + 176 (&V.arena; 11-15: 472), 248 = the arm's scratch word, the out slot 568 (hn).
   - code points: the end block of 11-15 (+0x55dc: s8 = SHB ; s9 = 1 ; j the clamp) is gone; every refusal jumps to the
     shared tail's clamp target_run+0x5660 (Tr2/Sp/A_tr_tailA.A_T_CLAMP) with rc in s8; the arm's own end reloads the op
     index s4 from the frame slot 424 at target_run+0x565c and falls into the clamp.

     a8A_s1      + 0x1678: [S1 + 568] := 0 ; a1 = S1 + 568 ; a0 = V ; jal want_def                  (ra + 0x1688)
     a8A_s2      + 0x1688: s8 = 2 ; s == NULL -> the clamp + 0x5660 | s3 = s ; a3 = 0 ; (hn & DEF_USED) == 0
                          or (hn & 0xf0) < 80 -> the grant + 0x491c | deflateReset(s)                (ra + 0x16c4)
     a8A_s3      + 0x16c4: rc != 0 -> + 0x5660 | a0 = hn & ~DEF_USED ; a2 = 16 ; a1 = &V.h[0].n ; the scan
     hset_loop8S + 0x16dc: the inlined dsl_hset's scan (a1 = &V.h[t].n, a2 = 16 - t): found -> + 0x4914 | + 0x4918
     a8A_found   + 0x4914: the slot's n := hn & ~DEF_USED                                             -> + 0x4918
     a8A_nf      + 0x4918: a3 = 1                                                                     -> + 0x491c
     a8A_cap     + 0x491c: the inlined dsl_zalloc's live cap (V.live + 96 over 4 MiB -> + 0x5660) |
                          [S1 + 248] := a3 ; tramp_alloc_raw_malloc(96)                              (ra + 0x4944)
     a8A_mal     + 0x4944: NULL -> + 0x5660 | s5 = the node ; __asan_memset(node, 0, 96)             (ra + 0x4958)
     a8A_link    + 0x4958: the node's header behind its two shadow checks ; V.arena = the node ; V.live += 96 ;
                          a1 = V.nbits: 0 -> flag 1's refill + 0x49b0 | its take + 0x4d64
     a8A_jn      + 0x565c: s4 = [S1 + 424] (the op index back)                                        -> + 0x5660 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (* A_ZCAP_80, the live cap constant (frame word 264) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A8_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1678)).      (** = A_ARM_ENTRY 8 *)
Definition A8_RET_WD : Z := (addr! (AddrA.f_target_run + 0x1688)).     (** ra of [jal want_def] *)
Definition A8_RET_RESET : Z := (addr! (AddrA.f_target_run + 0x16c4)).  (** ra of [jal deflateReset] *)
Definition A8_LOOP : Z := (addr! (AddrA.f_target_run + 0x16dc)).       (** the inlined dsl_hset's scan *)
Definition A8_NEXT : Z := (addr! (AddrA.f_target_run + 0x16f4)).       (** the scan's next slot *)
Definition A8_FOUND : Z := (addr! (AddrA.f_target_run + 0x4914)).      (** the slot found: store its n *)
Definition A8_NF : Z := (addr! (AddrA.f_target_run + 0x4918)).         (** not found (and the found path's join): a3 = 1 *)
Definition A8_Z : Z := (addr! (AddrA.f_target_run + 0x491c)).          (** the gz_header's grant *)
Definition A8_RET_MAL : Z := (addr! (AddrA.f_target_run + 0x4944)).    (** ra of [jal tramp_alloc_raw_malloc] (the header) *)
Definition A8_RET_MSET : Z := (addr! (AddrA.f_target_run + 0x4958)).   (** ra of [jal __asan_memset] (the header) *)
Definition A8_F1 : Z := (addr! (AddrA.f_target_run + 0x49b0)).         (** flag 1 (text): the refill *)
Definition A8_T1 : Z := (addr! (AddrA.f_target_run + 0x4d64)).         (** flag 1 (text): the take *)
Definition A8_X : Z := (addr! (AddrA.f_target_run + 0x5660)).          (** the shared tail's clamp (A_tr_tailA.A_T_CLAMP) *)
Definition A8_JN : Z := (addr! (AddrA.f_target_run + 0x565c)).         (** the arms' join before the clamp: s4 = [S1 + 424] *)
Definition A8_CAPC : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80.   (** the frame's slot 264: - (4 MiB - 127) *)
(* stage 2 (A8_segB) *)
Definition A8_TM0 : Z := (addr! (AddrA.f_target_run + 0x4d98)).        (** the time's four reads *)
Definition A8_TM1 : Z := (addr! (AddrA.f_target_run + 0x4dd4)).
Definition A8_TM2 : Z := (addr! (AddrA.f_target_run + 0x4e10)).
Definition A8_TM3 : Z := (addr! (AddrA.f_target_run + 0x4e48)).
Definition A8_TMS : Z := (addr! (AddrA.f_target_run + 0x4e84)).        (** h->time's store *)
Definition A8_ROS : Z := (addr! (AddrA.f_target_run + 0x4eb0)).        (** the os byte's read *)
Definition A8_OS : Z := (addr! (AddrA.f_target_run + 0x4ee8)).         (** h->os's store *)
Definition A8_RXF : Z := (addr! (AddrA.f_target_run + 0x4f00)).        (** the xflags byte's read *)
Definition A8_XF : Z := (addr! (AddrA.f_target_run + 0x4f38)).         (** h->xflags's store *)
Definition A8_N2 : Z := (addr! (AddrA.f_target_run + 0x4f50)).         (** flag 2 (hcrc): the reservoir's test *)
(* stage 3 (A8_segC) *)
Definition A8_T2 : Z := (addr! (AddrA.f_target_run + 0x4f98)).         (** flag 2 (hcrc): the take *)
Definition A8_N3 : Z := (addr! (AddrA.f_target_run + 0x4fd0)).         (** flag 3 (extra): the reservoir's test *)
Definition A8_T3 : Z := (addr! (AddrA.f_target_run + 0x5018)).         (** flag 3 (extra): the take *)
Definition A8_EX : Z := (addr! (AddrA.f_target_run + 0x5040)).         (** the extra field *)
Definition A8_RET_TAKE : Z := (addr! (AddrA.f_target_run + 0x505c)).   (** ra of [jal dsl_take] *)
Definition A8_RET_MAL2 : Z := (addr! (AddrA.f_target_run + 0x508c)).   (** ra of [jal tramp_alloc_raw_malloc] (the extra's copy) *)
Definition A8_RET_MSET2 : Z := (addr! (AddrA.f_target_run + 0x50a0)).  (** ra of [jal __asan_memset] (the extra's copy) *)
Definition A8_XS : Z := (addr! (AddrA.f_target_run + 0x5108)).         (** h->extra's store = ra of [jal __asan_memcpy] *)
Definition A8_XE : Z := (addr! (AddrA.f_target_run + 0x5140)).         (** the extra's end: s6, s4, s8, s2 back *)
Definition A8_S4 : Z := (addr! (AddrA.f_target_run + 0x5150)).         (** flag 4 (name): the reservoir's test *)
(* stage 3, the rest, and stage 4 (A8_segD) *)
Definition A8_T4 : Z := (addr! (AddrA.f_target_run + 0x519c)).         (** flag 4 (name): the take *)
Definition A8_NM : Z := (addr! (AddrA.f_target_run + 0x51c0)).         (** the name: dsl_cstr *)
Definition A8_RET_NM : Z := (addr! (AddrA.f_target_run + 0x51c8)).     (** ra of the name's [jal dsl_cstr] *)
Definition A8_S5 : Z := (addr! (AddrA.f_target_run + 0x51e4)).         (** flag 5 (comment): the reservoir's test *)
Definition A8_T5 : Z := (addr! (AddrA.f_target_run + 0x5234)).         (** flag 5 (comment): [S1 + 424] := s4 ; the take *)
Definition A8_CM : Z := (addr! (AddrA.f_target_run + 0x525c)).         (** the comment: dsl_cstr *)
Definition A8_RET_CM : Z := (addr! (AddrA.f_target_run + 0x5264)).     (** ra of the comment's [jal dsl_cstr] *)
Definition A8_SH : Z := (addr! (AddrA.f_target_run + 0x5280)).         (** deflateSetHeader's call *)
Definition A8_RET_SH : Z := (addr! (AddrA.f_target_run + 0x528c)).     (** ra of [jal deflateSetHeader] *)
Definition A8_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x531c)).   (** ra of [jal dsl_note] *)
Definition A_FMT_def_headerA : Z := AddrA.d___str__49.                 (** "def_header wb=%d xlen=%u ... rc=%d\n" (auipc at + 0x5304, - 1804) *)

(* MINE (11-15's, unchanged): the slow path of an inlined read in its SECOND form (flags 4 and 5 on r2): `bnez k ->
   slow` (taken) ; slow: `and y,a0,7 ; blt y,k -> back` (taken). ks <> 0 is in the context, as for rd_slowS; the next
   step is the `lbu` *)
Ltac rd_slowB_8 v ks :=
  lazymatch goal with
  | AOK : addr_ok _ ks |- _ =>
      let KR := fresh "KR" in
      assert (KR : 1 <= ks <= 7) by (destruct AOK as [?|(? & ?)]; lia);
      rewrite (sxb_small ks) by lia;
      zstep; (let G := fresh "G" in (brF_t G; try clear G));
      zstep; zstep;
      rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [?|(? & ?)]); lia)
  end.

(* a high byte: sll x,x,8 of the byte b, as the stepper renders it, put as b * 256 (11-15's, unchanged) *)
Ltac shl8_8 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.

(* the four bytes of the inlined 32-bit read put together (or ; or ; sll 16 ; or), as the stepper renders it: lor_shl8S
   for 16 bits, twice (11-15's, unchanged: no register or code point) *)
Lemma time_lor_8 : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (b1 * 256) b0) (Z.shiftl (Z.lor (b3 * 256) b2) 16 mod 18446744073709551616)
  = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  rewrite (lor_shl8S b1 b0), (lor_shl8S b3 b2) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 16) with 65536.
  rewrite (Z.mod_small ((b3 * 256 + b2) * 65536)) by lia.
  set (lo := b1 * 256 + b0). set (hi := b3 * 256 + b2).
  assert (LO : 0 <= lo < 65536) by (subst lo; lia). assert (HI : 0 <= hi) by (subst hi; lia).
  replace (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216) with (hi * 65536 + lo) by (subst lo hi; lia).
  clearbody lo hi.
  rewrite Z.lor_comm. symmetry. change 65536 with (2 ^ 16). rewrite <- Z.shiftl_mul_pow2 by lia.
  apply Z.add_nocarry_lor. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.ltb_spec n 16) as [L|G].
  - rewrite (Z.shiftl_spec_low hi 16 n) by lia. reflexivity.
  - assert (T : Z.testbit lo n = false)
      by (rewrite <- (Z.mod_small lo (2 ^ 16)) by (change (2 ^ 16) with 65536; lia); apply Z.mod_pow2_bits_high; lia).
    rewrite T. apply andb_false_r.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* the register file between the arm's segments: sp = s1 = S1, s10 = V; the other registers are parameters *)

  (** [a8A_s1]: the out slot [S1 + 568] := 0 ; a1 = its address ; a0 = V ; jal want_def *)
  Lemma a8A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w568 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 568) [C8 w568] -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C568 R568 K. unfold A8_ENTRY, A8_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a8A_s2]: back from want_def (a0 = s): s8 = 2 ; s == NULL -> the clamp | s3 = s ; a0 = hn ; a3 = 0 ;
      (hn & DEF_USED) == 0 -> the grant | (hn & 0xf0) < 80 -> the grant | deflateReset(s) *)
  Lemma a8A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv hn : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= pv < 2^64 -> 0 <= hn < 2^64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rng RNG (S1 + 568) 8 ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_X) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> (Z.land hn 256 = 0 \/ Z.land hn 240 < 80) -> forall y10 y11 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 (wz 0) x14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_Z) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> Z.land hn 256 <> 0 -> 80 <= Z.land hn 240 ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_RESET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz 80) x12 (wz 0) x14 x15
                                 x16 x17 x18 (wz pv) x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateReset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH PVR HR C568 RF KS KZ KR. unfold A8_RET_WD, A8_X, A8_Z, A8_RET_RESET in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1688))) by (cbn; lia).
    (* li s8,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - (* j + 0x5660 *)
      subst pv. brF_f G0. try clear G0. zstep. eapply KS; reflexivity.
    - brF_t G0. try clear G0.
      (* mv s3,a0 ; ld a0,568(s1) ; and a1,a0,256 ; li a3,0 ; bnez a1 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eqb_spec (Z.land hn 256) 0) as [U0|U1].
      + (* j + 0x491c *)
        brF_f G1. try clear G1. zstep. eapply KZ; [exact P1| left; exact U0].
      + brF_t G1. try clear G1.
        (* and a0,a0,240 ; li a1,80 ; bgeu a0,a1 *)
        zstep. zstep. zstep.
        destruct (Z.ltb_spec (Z.land hn 240) 80) as [L0|L1].
        * brF_f G2. try clear G2. zstep. eapply KZ; [exact P1| right; exact L0].
        * brF_t G2. try clear G2.
          (* mv a0,s3 ; jal deflateReset *)
          zstep. zstep. eapply KR; [exact P1| exact U1| exact L1].
  Qed.

  (** [a8A_s3]: back from deflateReset (a0 = rc, as a u64): rc != 0 -> the clamp | a0 = hn & ~DEF_USED ;
      a2 = 16 ; a1 = &V.h[0].n (the frame's slot 192) ; the scan *)
  Lemma a8A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcv hn : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= rcv < 2^64 -> 0 <= hn < 2^64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 192) 8 ->
    (1 <= rcv ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_X) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land hn (-257)))
                                 (wz (vA + 24 * 0 + 208)) (wz (16 - 0)) x13 x14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_LOOP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_RESET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH RR HR C568 C192 R568 R192 K1 K0. unfold A8_RET_RESET, A8_LOOP, A8_X in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x16c4))) by (cbn; lia).
    change (24 * 0) with 0 in K0. rewrite Z.add_0_r in K0. change (16 - 0) with 16 in K0.
    (* beqz a0 *)
    zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_t G0. try clear G0.
      (* ld a0,568(s1) ; and a0,a0,-257 ; li a2,16 ; ld a1,192(s1) *)
      zstep. zstep. zstep. zstep.
      rewrite ?(land_m257A hn HR). apply K0. reflexivity.
    - (* j + 0x5660 *)
      brF_f G0. try clear G0. zstep. apply K1. lia.
  Qed.

  (** [hset_loop8S] + 0x16dc: the scan, by induction on the slots left. a1 = &V.h[t].n (the kind 16 below, the
      pointer 8 below), a2 = 16 - t ; kind == K_DEF and pointer == s (s3) -> + 0x4914 ; else the next slot ; none ->
      + 0x4918. No shadow check and no store *)
  Lemma hset_loop8S : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2^64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y11 y12 y13 y14 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) y11 y12 y13 y14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_NF) fc None m (seg_rom psegs))) ->
    (forall (slot : Z) (y12 y13 y14 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208))
                                 y12 y13 y14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_FOUND) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208))
                              (wz (16 - t)) x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF VR FV T0 TC C1 PVR KN KH; [lia|].
    unfold A8_LOOP, A8_NF, A8_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V0. destruct V0 as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    (* the stepper finds a cell by its base's TEXT: the slot's base as the folded a1 - 16 *)
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    (* lw a3,-16(a1) (the kind) ; li a4,3 ; bne a3,a4 *)
    zstep. rewrite (sx32_small k) by lia. zstep. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z13 z14 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208))
                                (wz (16 - t)) z13 z14 x15 x16 x17
                                x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A8_NEXT) fc None m (seg_rom psegs))).
    { intros z13 z14 HF. rewrite HF in KN, KH. unfold A8_NEXT.
      (* add a2,a2,-1 ; add a1,a1,24 ; bnez a2 *)
      zstep. zstep. zstep.
      destruct c as [|c'].
      - (* the last slot: bnez not taken ; j + 0x4918 *)
        brF_f G2. try clear G2. zstep. apply KN. reflexivity.
      - brF_t G2. try clear G2.
        replace (vA + 24 * t + 232) with (vA + 24 * (t + 1) + 208) by lia.
        replace (16 - t + -1) with (16 - (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact VR| exact FV| lia| lia| lia| lia| |].
        + intros HN y11 y12 y13 y14. apply KN. exact HN.
        + intros slot' y12 y13 y14 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      (* ld a3,-8(a1) (the pointer) ; bne a3,s3 *)
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + (* j + 0x4914 *)
        subst p. brF_f G1. try clear G1. zstep. apply (KH t). rewrite ?Z.eqb_refl. reflexivity.
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
    Unshelve. all: exact (wz 0).
  Qed.

  (** [a8A_found] + 0x4914: sd a0,0(a1): the slot's n := nv (no shadow check) ; + 0x4918 *)
  Lemma a8A_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> amem_rng vA VSIZE -> mem_inv psegs m -> rng RNG vA VSIZE ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2^64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208))
                                 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_NF) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208))
                              x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_FOUND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF VR MI FV SR NTH NVR K. unfold A8_FOUND, A8_NF in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (3, pv, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    (* the stepper finds a cell by its base's TEXT: the slot's base as V + 24 slot + 192 *)
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,0(a1) *)
    zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      eapply (K mf); [exact M| exact WM| exact MI| ] end.
    destruct KEEP as (VLO' & VH1 & VH2 & VHI).
    assert (HL' : length (mv_h (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegs _ vA _ HL')). cbn [mv_h set_h]. rewrite EHS, <- LPRE, set_nth_mid.
    split; [| split].
    - change (vcells_lo (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_lo v).
      eapply rw_cells_munch; [exact VLO'| eassumption|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (3, pv, nv) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_munch; [exact VH1| eassumption|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell. replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) by lia. eassumption.
      + eapply rw_cells_munch; [exact VH2| eassumption|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - change (vcells_hi (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_hi v).
      eapply rw_cells_munch; [exact VHI| eassumption|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

  (** [a8A_nf] + 0x4918: a3 = 1 (the stream was reset) ; + 0x491c *)
  Lemma a8A_nf : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz 1) x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_Z) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_NF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A8_NF, A8_Z in *.
    (* li a3,1 *)
    zstep. exact K.
  Qed.

  (** [a8A_cap] + 0x491c: the inlined dsl_zalloc's head for the 80-byte gz_header (a 96-byte node): a0 = V.live +
      [S1 + 264] - 32 ; the live cap (V.live + 96 over 4 MiB -> the clamp, s8 still 2) | [S1 + 248] := a3 (the reset
      flag, kept across the call) ; a0 = 96 ; jal tramp_alloc_raw_malloc *)
  Lemma a8A_cap : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> amem_rng vA VSIZE -> rng RNG vA VSIZE -> 0 <= mv_live v < 2 ^ 62 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 264) [C8 (wz A8_CAPC)] -> rng RNG (S1 + 264) 8 ->
    rw_cells psegs m (S1 + 248) [C8 w248] -> rng RNG (S1 + 248) 8 ->
    (4194304 < mv_live v + 96 -> forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_X) fc None m (seg_rom psegs))) ->
    (mv_live v + 96 <= 4194304 -> forall (y11 y12 : word) m', munch [(S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rw_cells psegs m' (S1 + 248) [C8 x13] ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 96) y11 y12 x13 x14 x15 x16
                                 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_Z) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V RV FV UR S0 SH MI C264 R264 C248 R248 KX KM.
    unfold A8_Z, A8_X, A8_RET_MAL, A8_CAPC, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    vat_open V.
    (* ld a0,184(s10) ; lui a1,.. ; ld a2,264(s1) ; add a0,a2,a0 ; add a0,a0,-32 ; addw a1,a1,-1 ; bltu a0,a1 *)
    do 7 zstep.
    destruct (Z_le_dec (mv_live v + 96) 4194304) as [LE|GT].
    - brF_f B0. try clear B0.
      pose proof (munch_refl [(S1 + 248, S1 + 256)] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
      (* sd a3,248(s1) ; li a0,96 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. zstep. eapply KM; [exact LE| eassumption..].
    - brF_t B0. try clear B0. eapply KX. lia.
  Qed.

  (** [a8A_mal] back from the malloc (a0 = p): p == NULL -> the clamp | s5 = p ; __asan_memset(p, 0, 96) *)
  Lemma a8A_mal : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_X) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz 96)
                                 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A8_RET_MAL, A8_RET_MSET, A8_X in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4944))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B0. try clear B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s5,a0 ; li a2,96 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a8A_link] back from the memset (s5 = p, s6 = SHB): the node's header behind its two shadow checks, [p] =
      V.arena, [p + 8] = 96, V.arena = p, V.live += 96 ; a1 = V.nbits (loaded between the stores) ; nbits == 0 ->
      flag 1's refill + 0x49b0 | its take + 0x4d64. Over raw cells *)
  Lemma a8A_link : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used nb : Z) (hd n0 n1 : word)
      (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= used < 2 ^ 62 -> 0 <= nb < 2 ^ 31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    0 <= vA -> vA + 648 <= 2 ^ 47 ->
    mem_inv psegs m ->
    p + 96 <= S1 ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m (vA + 580) [C4 (wz nb)] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    (p + 16 <= vA + 176 \/ vA + 192 <= p) -> (p + 16 <= vA + 580 \/ vA + 584 <= p) ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 ->
    rng RNG (S1 + 496) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG (vA + 580) 4 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (nb = 0 -> forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz 96)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + 96))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (used + 96)) (wz nb) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_F1) fc None m' (seg_rom psegs))) ->
    (nb <> 0 -> forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz 96)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + 96))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (used + 96)) (wz nb) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_T1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMP UR NBR S0 S1H V0 VH MI PS SH0 SH8 C496 CV0 CV8 CNB CP0 CP8 SEPV SEPN
           R0 R8 R496 RV0 RV8 RNB RP0 RP8 KF KT.
    unfold A8_RET_MSET, A8_F1, A8_T1 in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4958))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s5,3 ; add a0,a0,s6 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s5,8 ; sd a1,0(s5) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1: the read fact is taken at the memory after the store *)
    zstep. zstep. sh1 SH8. zstep. zstep. brF_t0 B1.
    (* li a0,96 ; sd a0,8(s5) ; ld a0,184(s10) ; lw a1,580(s10) *)
    zstep. zstep. zstep. zstep. rewrite (sx32_small nb) by lia.
    (* add a0,a0,96 ; sd s5,176(s10) ; sd a0,184(s10) ; bnez a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec nb 0) as [N0|N1].
    - subst nb. brF_f B2. try clear B2. eapply KF; [reflexivity| eassumption..].
    - brF_t B2. try clear B2. eapply KT; [exact N1| eassumption..].
  Qed.

  (** [a8A_jn] + 0x565c, the arms' join before the clamp: s4 = [S1 + 424] (the op index back) ; + 0x5660 *)
  Lemma a8A_jn : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (k : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 424) [C8 (wz k)] -> rng RNG (S1 + 424) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz k) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_X) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_JN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C424 R424 K. unfold A8_JN, A8_X in *.
    (* ld s4,424(s1) *)
    zstep. exact K.
  Qed.

End Seg.
