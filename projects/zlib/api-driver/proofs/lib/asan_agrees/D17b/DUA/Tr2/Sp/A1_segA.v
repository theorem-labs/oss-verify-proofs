(*                      (api r2         , ASan pin         , lps         ; row A_A01): THE MACHINE SEGMENTS OF ARM 1
   (OP_COMPRESS) of the r2 ASan target_run, ported from           's e12 base of the 11-15                            
   (      ). r2's arm 1 is the 11-15 code at new offsets (                                , from the r2 listing):
     + 0x117c entry: unpoison dlen (sb zero,4(s7)) ; a1 = [[S1 + 488] + 4] = sc_in ; s8 = 2 ; sc_in = 0 -> + 0x42fc ;
              a0 = [[S1 + 472] + 28] = sc_out ; sc_out = 0 -> + 0x42fc ; stage_bytes(V, sc_in, 8192, 1) (ra + 0x11b4)
     + 0x11b4 s2 = n ; compressBound(n) (ra + 0x11bc) ; + 0x11bc flag 1's fill ; + 0x4078 its take ;
     + 0x40d0 min(bound, 16384) | + 0x4098 / + 0x40e4 / + 0x4120 the 16-bit read mod 16385 ; + 0x4150 dlen := a0 ;
     + 0x4158 the level byte ; + 0x41d0 flag 2's fill ; + 0x4214 s5 = s4 (the op index), flag 2's take ;
     + 0x4248 compress (ra + 0x4254) | + 0x4260 compress2 (ra + 0x4270) ; + 0x4274 dsl_note (ra + 0x428c) ;
     dsl_report (ra + 0x42bc) ; keep (ra + 0x42d4) | + 0x42d8 the failure note (ra + 0x42f4) ;
     + 0x42f4 s8 = (rc <> 0) ; s4 = s5 ; + 0x42fc re-poison dlen ; j + 0x5660 (the clamp tail, then the join + 0x56cc).
   r2 registers (ArmStmtA.arm_regsA): s1 = S1, s4 = the op index, s6 = SHB, s7 = SB = shadow_of FB, s8 = rc,
   s10 = V (11-15: s8 = SHB, s6 = rc, s11 = V). &dlen = FB + 32 in the frame word 208 (11-15: slot 192); sc_in /
   sc_out through the auipc bases AddrA.p_target_run__514 / __51c in the words 488 / 472 (+ 4 / + 28 =
   AddrA.d_sc_in / d_sc_out). The walks are the 11-15 ones with these registers and offsets; the 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image; arm 1, the pilot): Orig/DUA/Sp/A1_segA.v,
   DRAFT r2 (r1c 3b5737ea held thirteen segments and built; r2 adds the ten of the inlined readers: a1A_f1, a1A_t1,
   a1A_clamp, a1A_u16a, a1A_u16b, a1A_u16c, a1A_dl, a1A_lv, a1A_f2, a1A_t2; and it Requires       's ASegKitA in the
   place of its two local copies, and my A_inlrdV for the flag's two VM records):
   THE MACHINE SEGMENTS OF ARM 1 (dsl.c OP_COMPRESS: compress / compress2), INLINED in target_run
   (AddrA.f_target_run = [a1115]), in the footprint form (evtF over RNG), in the style of       's segment texts.
   A NEW text: the patched                walks dsl_step's code and has no twin. CONTRACT-FREE (the board,       ):
   no Require of ArmStmtA or SpineStmtA.
   Listing of record:                                           ; the arm: + 0x1174 .. + 0x11f8 and + 0x4358 ..
   + 0x45ec (221 instructions with the report stubs; 8 calls; one way out, `j` to the exit + 0x58e8), and five
   slow paths of the inlined byte reads (+ 0x5e90, + 0x6068, + 0x6074, + 0x6080, + 0x6098).

   THE ARM (target_run +), from the listing:
     + 0x1174  unpoison dlen (sb 0 at SB + 4) ; a1 = [[S1 + 488] - 2020] (sc_in) ; s6 = 2 ; sc_in = 0 -> + 0x45e4 ;
               a0 = [[S1 + 472] - 1996] (sc_out) ; sc_out = 0 -> + 0x45e4 ;
               stage_bytes(V, sc_in, 8192, 1)                                          (ra + 0x11ac)
     + 0x11ac  s2 = n ; compressBound(n)                                               (ra + 0x11b4)
     + 0x11b4  FLAG 1's FILL (count = 0: one program byte, or 0 at the end, into the reservoir) ; + 0x4368
     + 0x4368  FLAG 1's TAKE (a1 = the count after it) ; flag = 1 -> + 0x43c0 ; flag = 0 -> + 0x4388
     + 0x43c0  a0 = min(bound, 16384) ; + 0x4440
     + 0x4388  the first byte of the 16-bit read (a2) ; + 0x43d4
     + 0x43d4  its second byte, << 8 (a0) ; + 0x4410
     + 0x4410  a0 = (the two bytes) mod 16385, as the compiler writes it ; + 0x4440
     + 0x4440  dlen := a0, through the frame word 208 (&dlen = FB + 32, the first local) ; + 0x4448
     + 0x4448  the level byte: s3 = (byte mod 11) - 1 (- 1 at the end of the program) ;
               the count (a1) = 0 -> + 0x44c0 ; else + 0x4504
     + 0x44c0  FLAG 2's FILL (a2 = the program's end) ; + 0x4504
     + 0x4504  FLAG 2's TAKE, which also loads a0 = sc_out and a2 = sc_in ; flag = 1 -> + 0x454c ; flag = 0 -> + 0x4534
     + 0x4534  flag 2 = 0: compress(sc_out, &dlen, sc_in, n)                           (ra + 0x4540) ; s3 = -1
     + 0x454c  flag 2 = 1: compress2(sc_out, &dlen, sc_in, n, level)                   (ra + 0x455c)
     + 0x4560  s4 = rc ; dsl_note(V, .str.39, level, n)                                (ra + 0x4578)
     + 0x4578  rc <> 0 -> + 0x45c4 | dlen > 16384 -> + 0x45c4 |
               dsl_report(V, .str.40, 0, sc_out, dlen)                                 (ra + 0x45a8)
     + 0x45a8  keep(V, 2, sc_out, dlen)                                                (ra + 0x45c0) ; -> + 0x45e0
     + 0x45c4  dsl_note(V, .str.41, rc, dlen)                                          (ra + 0x45e0)
     + 0x45e0  s6 = (rc <> 0)
     + 0x45e4  poison dlen (sb -8 at SB + 4) ; j the arm exit + 0x58e8
   Registers (contract r3, arm_regsA): sp = s1 = S1 (target_run's frame base), s7 = SB (the fake frame's shadow
   address), s8 = SHB, s9 = 1, s11 = V ; s5 = the op, untouched by the arm.

   THE READERS' SEGMENTS end in what my reader closes ask (Orig/DUA/Sp/A_inlrdS): VAT at the reader's new record
   (set_pc v (u8_pc v) for a byte; A_inlrdV's flag_fill_vmc / flag_take_vmc for a flag's two halves), mem_inv, a
   munch inside V's cursor cell and bit reservoir, wmono. The byte read's walk is       's (ASegKitA part B). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_* *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: H_flag's home (flag_ok / srliw1_small) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_inlrdV.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_A1_ENTRY : Z := (addr! (AddrA.f_target_run + 0x117c)).      (** [a1115] = A_ARM_ENTRY 1 *)
Definition A_A1_RET_STG : Z := (addr! (AddrA.f_target_run + 0x11b4)).    (** ra of [jal stage_bytes] *)
Definition A_A1_RET_CB : Z := (addr! (AddrA.f_target_run + 0x11bc)).     (** ra of [jal compressBound]: flag 1 *)
Definition A_A1_RET_C : Z := (addr! (AddrA.f_target_run + 0x4254)).      (** ra of [jal compress] *)
Definition A_A1_RET_C2 : Z := (addr! (AddrA.f_target_run + 0x4270)).     (** ra of [jal compress2] *)
Definition A_A1_NOTE : Z := (addr! (AddrA.f_target_run + 0x4274)).       (** the note after the one-shot call *)
Definition A_A1_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x428c)).   (** ra of that [jal dsl_note] *)
Definition A_A1_RET_REPORT : Z := (addr! (AddrA.f_target_run + 0x42bc)). (** ra of [jal dsl_report] *)
Definition A_A1_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x42d4)).   (** ra of [jal keep] *)
Definition A_A1_X5C4 : Z := (addr! (AddrA.f_target_run + 0x42d8)).       (** the failure note *)
Definition A_A1_X5E0 : Z := (addr! (AddrA.f_target_run + 0x42f4)).       (** s6 = (rc <> 0); ra of the failure note *)
Definition A_A1_X5E4 : Z := (addr! (AddrA.f_target_run + 0x42fc)).       (** poison dlen, then the exit *)
Definition A_A1_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** r2: the way out, `j` to the clamp tail (A_tr_tailA.A_T_CLAMP), then the join + 0x56cc *)
Definition A_FMT_compressA : Z := AddrA.d___str__38.                     (** the note's format, [a1115] *)
Definition A_W_compressA : Z := AddrA.d___str__39.                       (** the report's label, [a1115] *)
Definition A_FMT_compress_failA : Z := AddrA.d___str__40.                (** the failure note's format, [a1115] *)
Definition A_A1_C : Z := (addr! (AddrA.f_target_run + 0x4248)).          (** flag 2 = 0: the compress call *)
Definition A_A1_C2 : Z := (addr! (AddrA.f_target_run + 0x4260)).         (** flag 2 = 1: the compress2 call *)
Definition A_A1_P514 : Z := AddrA.p_target_run__514.                     (** r2: the frame's word 488: sc_in = [it + 4] = [AddrA.d_sc_in] *)
Definition A_A1_P51C : Z := AddrA.p_target_run__51c.                     (** r2: the frame's word 472: sc_out = [it + 28] = [AddrA.d_sc_out] *)
Definition A_A1_K1 : Z := (addr! (AddrA.f_target_run + 0x4078)).         (** flag 1's take *)
Definition A_A1_CLAMP : Z := (addr! (AddrA.f_target_run + 0x40d0)).      (** flag 1 = 1: min(bound, 16384) *)
Definition A_A1_U16 : Z := (addr! (AddrA.f_target_run + 0x4098)).        (** flag 1 = 0: the 16-bit read's first byte *)
Definition A_A1_U16B : Z := (addr! (AddrA.f_target_run + 0x40e4)).       (** its second byte *)
Definition A_A1_U16C : Z := (addr! (AddrA.f_target_run + 0x4120)).       (** the two bytes mod 16385 *)
Definition A_A1_DL : Z := (addr! (AddrA.f_target_run + 0x4150)).         (** dlen := a0 *)
Definition A_A1_LV : Z := (addr! (AddrA.f_target_run + 0x4158)).         (** the level byte *)
Definition A_A1_F2 : Z := (addr! (AddrA.f_target_run + 0x41d0)).         (** flag 2's fill *)
Definition A_A1_T2 : Z := (addr! (AddrA.f_target_run + 0x4214)).         (** flag 2's take *)

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [snez_int_nzA] and [frameA_facts] are ASegKitA's (      's helpers text): no local copy here *)

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)
  Let DL : Z := FB + 32.                    (* &dlen, the arm's one local: the frame's word 208 holds it *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s7 = SB, s11 = V; s8 and s9 stay variables where a segment does not read them *)

  (** [a1A_s2]: back from stage_bytes (a0 = the staged count n): s2 = n ; jal compressBound *)
  Lemma a1A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_CB) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compressBound) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_STG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_STG, A_A1_RET_CB in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x11b4))) by (cbn; lia).
    (* mv s2,a0 ; jal compressBound *)
    zstep. zstep. exact K.
  Qed.

  (** [a1A_s6]: + 0x4560 (s4 = rc already): dsl_note(V, .str.39, level, n), the level in s3 and n in s2 *)
  Lemma a1A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw lw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_compressA) lw
                              nw x14 x15 x16 x17 nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_NOTE, A_A1_RET_NOTE, A_FMT_compressA in *.
    (* auipc a0 ; add a1,a0,388 ; mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a1A_x5e4]: + 0x45e4: poison dlen (sb -8 at SB + 4) ; j the arm exit. s6 is what the arm left there *)
  Lemma a1A_x5e4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] -> rng RNG (SB + 4) 1 ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C4 R4 K. unfold A_A1_X5E4, A_A1_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 4, Z.shiftr FB 3 + SHB + 5)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,4(s7) ; j *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
    eapply K; eassumption.
  Qed.

  (** [a1A_x5e0]: + 0x42f4 (keep's return through the `j`, and the failure note's return): r2: s8 = (rc <> 0), rc in
      s4 ; s4 = s5 (the op index saved at + 0x4214) ; then [a1A_x5e4] *)
  Lemma a1A_x5e0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] ->
    rng RNG (SB + 4) 1 ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x21 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB MI C4 R4 K. unfold A_A1_X5E0 in *.
    (* snez s8,s4 ; mv s4,s5 *)
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      eapply (a1A_x5e4 Q RNG m b4); [exact AMB| exact MI| exact C4| exact R4|].
      intros m' MU WM MI' C4'. exact (K m' MU WM MI' C4').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      eapply (a1A_x5e4 Q RNG m b4); [exact AMB| exact MI| exact C4| exact R4|].
      intros m' MU WM MI' C4'. exact (K m' MU WM MI' C4').
  Qed.

  (* ===================================================================== *)
  (** r1: the segments that read target_run's frame slots and the scratch pointers *)
  (* ===================================================================== *)

  (** [a1A_s1]: the arm's entry: unpoison dlen (sb 0 at SB + 4) ; a1 = [[S1 + 488] + 4] = sc_in ; s8 = 2 ;
      a0 = [[S1 + 472] + 28] = sc_out (both nonzero: the scratch layer; a zero one would go to + 0x42fc) ;
      stage_bytes(V, sc_in, 8192, 1) *)
  Lemma a1A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (DI DO : Z) (b4 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DI < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] ->
    rw_cells psegs m (S1 + 488) [C8 (wz A_A1_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] ->
    ro_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    (SB + 5 <= S1 + 472 \/ S1 + 496 <= SB + 4) ->
    rng RNG (SB + 4) 1 -> rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A_A1_RET_STG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 1)
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DIR DOR AMB S0 S1H MI C4 C464 C448 CI CO SEPS R4 R464 R448 RIMG K.
    unfold A_A1_ENTRY, A_A1_RET_STG, A_A1_P514, A_A1_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 4, Z.shiftr FB 3 + SHB + 5)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sb zero,4(s7) ; ld a0,488(s1) ; ld a1,4(a0) ; li s8,2 ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep. brF_t G0. try clear G0.
    (* ld a0,472(s1) ; ld a0,28(a0) ; bnez a0 *)
    zstep. zstep. zstep. brF_t G1. try clear G1.
    (* lui a2,0x2 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a1A_c]: + 0x4534 (flag 2 = 0; a0 = sc_out and a2 = sc_in from the flag's take): a1 = [S1 + 208] = &dlen ;
      a3 = n ; compress(sc_out, &dlen, sc_in, n) *)
  Lemma a1A_c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_C) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz DL) x12 nw x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compress) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C192 R192 K. unfold A_A1_C, A_A1_RET_C in *. subst DL.
    (* ld a1,208(s1) ; mv a3,s2 ; jal compress *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a1A_c2]: + 0x454c (flag 2 = 1): a1 = &dlen ; a3 = n ; a4 = the level ; compress2(sc_out, &dlen, sc_in, n, level) *)
  Lemma a1A_c2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw lw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_C2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz DL) x12 nw lw x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compress2) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              nw lw x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_C2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C192 R192 K. unfold A_A1_C2, A_A1_RET_C2 in *. subst DL.
    (* ld a1,208(s1) ; mv a3,s2 ; mv a4,s3 ; jal compress2 *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a1A_rc]: back from compress (a0 = rc): s4 = rc ; s3 = -1 ; j the note at + 0x4560 *)
  Lemma a1A_rc : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (-1)) rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_C)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_C, A_A1_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4254))) by (cbn; lia).
    (* mv s4,a0 ; li s3,-1 ; j *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a1A_rc2]: back from compress2 (a0 = rc): s4 = rc ; the note at + 0x4560 follows *)
  Lemma a1A_rc2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_NOTE) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_C2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_C2, A_A1_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4270))) by (cbn; lia).
    (* mv s4,a0 *)
    zstep. exact K.
  Qed.

  (** [a1A_s7]: back from the note: rc <> 0 -> + 0x45c4 | dlen > 16384 -> + 0x45c4 |
      s2 = [S1 + 472] ; dsl_report(V, .str.40, 0, sc_out, dlen) *)
  Lemma a1A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv dl DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= dl < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (z10 z14 : word), rcv <> 0 \/ 16384 < dl ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) z10 x11 x12 x13 z14 x15 x16 x17
                                 x18 x19 (wz rcv) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_X5C4) fc None m (seg_rom psegs))) ->
    (rcv = 0 -> dl <= 16384 ->
       evtF psegs RNG Q (MS (mkR (wz A_A1_RET_REPORT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_compressA) (wz 0)
                                 (wz DO) (wz dl) x15 x16 x17 (wz A_A1_P51C) x19 (wz rcv) x21 x22 (wz SB) x24 x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz rcv) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR DLR DOR AMB S0 S1H CDL C192 C448 CO RDL R192 R448 RIMG KE KR.
    unfold A_A1_RET_NOTE, A_A1_RET_REPORT, A_A1_X5C4, A_A1_P51C, A_W_compressA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x428c))) by (cbn; lia).
    (* bnez s4 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f G0. try clear G0.
      (* ld a0,208(s1) ; ld a4,0(a0) ; lui a0,0x4 ; bltu a0,a4 *)
      zstep. zstep. zstep. zstep.
      destruct (Z_le_gt_dec dl 16384) as [LE|GT].
      + brF_f G1. try clear G1.
        (* ld s2,472(s1) ; ld a3,28(s2) ; auipc ; add a1 ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        exact (KR eq_refl LE).
      + brF_t G1. try clear G1. apply KE. right. lia.
    - brF_t G0. try clear G0. apply KE. left. exact R1.
  Qed.

  (** [a1A_s8]: back from the report: a2 = sc_out (through s2) ; a3 = dlen ; a1 = 2 ; a0 = V ; jal keep *)
  Lemma a1A_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= dl < 2^64 -> 0 < DO < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 2) (wz DO) (wz dl)
                              x14 x15 x16 x17 (wz A_A1_P51C) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27
                              x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz A_A1_P51C) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_REPORT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DLR DOR AMB S0 S1H CDL C192 CO RDL R192 RIMG K.
    unfold A_A1_RET_REPORT, A_A1_RET_KEEP, A_A1_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x42bc))) by (cbn; lia).
    (* ld a2,28(s2) ; ld a0,208(s1) ; ld a3,0(a0) ; li a1,2 ; mv a0,s10 ; jal keep *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a1A_s8r]: back from keep: j + 0x45e0 *)
  Lemma a1A_s8r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5E0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_KEEP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_A1_RET_KEEP, A_A1_X5E0 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x42d4))) by (cbn; lia).
    (* j *)
    zstep. exact K.
  Qed.

  (** [a1A_s9]: + 0x45c4 (the call failed, or dlen is too large): dsl_note(V, .str.41, rc, dlen) ; it returns to
      + 0x45e0 *)
  Lemma a1A_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl : Z) (rw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= dl < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] ->
    rng RNG DL 8 -> rng RNG (S1 + 208) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A_A1_X5E0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_compress_failA) rw
                              (wz dl) x14 x15 x16 x17 x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rw x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_X5C4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DLR AMB S0 S1H CDL C192 RDL R192 K.
    unfold A_A1_X5C4, A_A1_X5E0, A_FMT_compress_failA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    (* ld a0,208(s1) ; ld a3,0(a0) ; auipc ; add a1 ; mv a0,s10 ; mv a2,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (* ===================================================================== *)
  (** r2: the inlined readers' segments (s8 = SHB is read by every byte read) *)
  (* ===================================================================== *)

  (** [a1A_f1]: back from compressBound (a0 = the bound, kept): FLAG 1's FILL: the count is 0 -> one inlined byte
      read (or 0 at the end of the program), bits := it, count := 8 ; else nothing ; + 0x4368 *)
  Lemma a1A_f1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cbw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v ->
    (forall (m' : mem) (y11 y12 y13 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) cbw y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) cbw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_A1_RET_CB)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK K. unfold A_A1_RET_CB, A_A1_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x11bc))) by (cbn; lia).
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a1,580(s10) the count ; beqz a1 *)
    zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
    unfold flag_fill_vmc in K.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    - brF_t K1. clear K1.
      (* ld a1,16(s10) pc ; ld a2,32(s10) the end ; bltu a1,a2 *)
      zstep. zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_t K2. clear K2.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          (* lbu a1,0(a1) ; j + 0x435c ; li a2,8 ; sw a1,576(s10) ; sw a2,580(s10) *)
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the program is exhausted: bltu not taken ; j + 0x4358 ; li a1,0 ; li a2,8 ; sw ; sw *)
        brF_f K2. clear K2. zstep. zstep. zstep. zstep. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* bits are pending: beqz not taken ; j + 0x4368 *)
      brF_f K1. clear K1. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a1A_t1]: + 0x4368: FLAG 1's TAKE: the flag = bits & 1 ; bits >>= 1 ; count -= 1 (a1 = the count after it) ;
      flag <> 0 -> + 0x43c0 (the clamp of the bound) ; flag = 0 -> + 0x4388 (the 16-bit read) *)
  Lemma a1A_t1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    (forall (m' : mem) (y12 y13 : word), Z.land (mv_bits w) 1 <> 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_nbits w - 1)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_CLAMP) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y12 y13 : word), Z.land (mv_bits w) 1 = 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_nbits w - 1)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI BR NR RV FV KB1 KB0.
    unfold A_A1_K1, A_A1_CLAMP, A_A1_U16, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LB : 0 <= Z.land (mv_bits w) 1 < 2).
    { pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E1. change (Z.ones 1) with 1 in E1. rewrite E1.
      change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. }
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a1,580(s10) the count ; lw a2,576(s10) the bits ; addw a1,a1,-1 ; and a3,a2,1 ; srlw a2,a2,1 *)
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
    zstep. zstep. zstep.
    rewrite ?(swrap32_id (mv_nbits w + -1)) by lia.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
    (* sw a2,576(s10) ; sw a1,580(s10) ; bnez a3 *)
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in KB1, KB0 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [B0|B1].
    - brF_f G. try clear G.
      eapply KB0; [exact B0| vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t G. try clear G.
      eapply KB1; [exact B1| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [a1A_clamp]: + 0x43c0 (flag 1 = 1; a0 = the bound): a0 = min(bound, 16384) ; + 0x4440 *)
  Lemma a1A_clamp : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (cb : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= cb < 2^64 ->
    (forall (y12 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.min cb 16384)) x11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_DL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz cb) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CR K. unfold A_A1_CLAMP, A_A1_DL in *.
    (* lui a2,0x4 ; bltu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec cb 16384) as [LT|GE].
    - brF_t G. try clear G. rewrite Z.min_l in K by lia. exact (K _).
    - brF_f G. try clear G.
      (* lui a0,0x4 ; j + 0x4440 *)
      zstep. zstep. rewrite Z.min_r in K by lia. exact (K _).
  Qed.

  (** [a1A_u16a]: + 0x4388 (flag 1 = 0): the FIRST byte of the 16-bit read: a2 = the byte (0 at the end of the
      program) ; a3 = the program's end, kept for the second read ; + 0x43d4 *)
  Lemma a1A_u16a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 (wz (u8_val v P)) (wz (mv_frame_end v))
                                 y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16B) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A_A1_U16, A_A1_U16B in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a3,32(s10) the end ; bgeu a0,a3 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) ; j + 0x43d4 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a2,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a1A_u16b]: + 0x43d4 (a2 = the first byte, kept ; a3 = the program's end): the SECOND byte, << 8, in a0
      (0 at the end of the program) ; + 0x4410 *)
  Lemma a1A_u16b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b0w : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P * 256)) x11 b0w y13 y14
                                 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_U16C) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 b0w (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A_A1_U16B, A_A1_U16C in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll a0,a0,8 ; j + 0x4410 *)
        zstep. zstep. zstep.
        rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a0,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a1A_u16c]: + 0x4410 (a0 = the second byte << 8, a2 = the first): a0 = (the two bytes) mod 16385, as the
      compiler writes it (or ; mulhu by [a1115] << 4 ; >> 30 ; the << 14 | 1 product ; sub ; and 0xffff) ; + 0x4440.
      The arithmetic is       's of arm 20 (its a20A_s3d), the same instructions *)
  Lemma a1A_u16c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b0 b1 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b0 < 256 -> 0 <= b1 < 256 ->
    (forall (y12 y13 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz ((b1 * 256 + b0) mod 16385)) x11 y12 y13
                                 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_DL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (b1 * 256)) x11 (wz b0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_U16C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B0R B1R K. unfold A_A1_U16C, A_A1_DL in *.
    (* or a0,a0,a2 ; lui a2,0xfffd ; sll a3,a0,0x30 ; sll a2,a2,4 ; mulhu a2,a3,a2 ; srl a2,a2,0x1e ; sll a3,a2,0xe ;
       or a2,a3,a2 ; lui a3,0x10 ; sub a0,a0,a2 ; addw a3,a3,-1 ; and a0,a0,a3 *)
    do 12 zstep.
    lazymatch goal with |- context [wz (Z.land (?e) 65535)] =>
      replace (Z.land e 65535) with ((b1 * 256 + b0) mod 16385)
        by (clear - B0R B1R; symmetry;
            rewrite ?(lor_shl8S b1 b0) by lia;
            assert (VR : 0 <= b1 * 256 + b0 < 65536) by lia;
            set (v := b1 * 256 + b0) in *; clearbody v; clear - VR;
            rewrite !Z.shiftl_mul_pow2 by lia; rewrite !Z.shiftr_div_pow2 by lia;
            assert (Q : (v * 2 ^ 48) mod 18446744073709551616 * 4294770688 / 2 ^ 64 mod 18446744073709551616 / 2 ^ 30
                        = v / 16385) by (Z.div_mod_to_equations; lia);
            rewrite !Q;
            assert (C : v / 16385 = 0 \/ v / 16385 = 1 \/ v / 16385 = 2 \/ v / 16385 = 3)
              by (Z.div_mod_to_equations; lia);
            change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
            destruct C as [C|[C|[C|C]]]; rewrite C;
            (lazymatch goal with |- context [Z.lor ?a ?b] =>
               let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
            Z.div_mod_to_equations; lia) end.
    exact (K _ _).
  Qed.

  (** [a1A_dl]: + 0x4440 (a0 = the length): dlen := a0, through the frame's word 208 (&dlen) ; + 0x4448 *)
  Lemma a1A_dl : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lenw : word) (j8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 208) [C8 (wz DL)] -> rw_cells psegs m DL [CB 8 j8] ->
    rng RNG (S1 + 208) 8 -> rng RNG DL 8 ->
    (forall m', munch [(DL, DL + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' DL [C8 lenw] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) lenw x11 (wz DL) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_LV) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) lenw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_DL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H MI C192 CDL R192 RDL K. unfold A_A1_DL, A_A1_LV in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    pose proof (munch_refl [(FB + 32, FB + 32 + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a2,208(s1) ; sd a0,0(a2) *)
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a1A_lv]: + 0x4448 (a1 = the reservoir's count after flag 1's take): the LEVEL byte: s3 = (byte mod 11) - 1
      (- 1 at the end of the program) ; the count = 0 -> + 0x44c0 (flag 2's fill ; a2 = the program's end) ;
      else + 0x4504 (flag 2's take) *)
  Lemma a1A_lv : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nb : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= nb <= 8 ->
    (forall (m' : mem) (y10 y13 y14 : word), nb = 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz nb) (wz (mv_frame_end v)) y13 y14
                                 x15 x16 x17
                                 x18 (wz (u8_val v P mod 11 + -1)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_F2) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y10 y12 y13 y14 : word), nb <> 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz nb) y12 y13 y14
                                 x15 x16 x17
                                 x18 (wz (u8_val v P mod 11 + -1)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz A_A1_T2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nb) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_LV) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS NBD K0 KN. unfold A_A1_LV, A_A1_F2, A_A1_T2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a2,32(s10) the end ; bgeu a0,a2 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K0. rd_rwS v P KN.
      destruct (Z.eqb_spec ks 0) as [KZ|KNZ].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; li a3,117 ; mul ; srl 8 ; subw ; sll 0x38 ; srl 0x39 ; add ; srl 3 ; li a4,11 ; mul ;
           subw a0,a0,a3 ; zext.b s3,a0 *)
        zstep. do 12 zstep.
        modk_fix20 b BR 11.
        (* add s3,s3,-1 ; beqz a1 *)
        zstep. zstep.
        destruct (Z.eq_dec nb 0) as [N0|N1].
        * brF_t G5. try clear G5.
          eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_f G5. try clear G5.
          (* j + 0x4504 *)
          zstep.
          eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. do 12 zstep.
        modk_fix20 b BR 11.
        zstep. zstep.
        destruct (Z.eq_dec nb 0) as [N0|N1].
        * brF_t G5. try clear G5.
          eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_f G5. try clear G5.
          zstep.
          eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li s3,-1 ; bnez a1 *)
      brF_t K2. clear K2.
      rd_missS v P. rd_rwS v P K0. rd_rwS v P KN. change (0 mod 11 + -1) with (-1) in K0, KN.
      zstep. zstep.
      destruct (Z.eq_dec nb 0) as [N0|N1].
      + brF_f G5. try clear G5.
        eapply K0; [exact N0| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + brF_t G5. try clear G5.
        eapply KN; [exact N1| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a1A_f2]: + 0x44c0 (the count is 0 ; a2 = the program's end): FLAG 2's FILL: one inlined byte read (or 0),
      bits := it, count := 8 ; + 0x4504 *)
  Lemma a1A_f2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v -> mv_nbits v = 0 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_T2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_F2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK NZ0 K. unfold A_A1_F2, A_A1_T2 in *.
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold flag_fill_vmc in K. rewrite (proj2 (Z.eqb_eq (mv_nbits v) 0) NZ0) in K.
    (* ld a0,16(s10) pc ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; j + 0x44f8 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
        zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a0,0 ; li a1,8 ; sw ; sw *)
      brF_t K2. clear K2. zstep. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a1A_t2]: + 0x4214: r2: s5 = s4 (the op index, restored at + 0x42f8) ; FLAG 2's TAKE, with the two scratch
      pointers loaded between: a0 = sc_out, a2 = sc_in ; flag <> 0 -> + 0x4260 (compress2) ; flag = 0 -> + 0x4248
      (compress) *)
  Lemma a1A_t2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (DI DO : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 < DI < 2^64 -> 0 < DO < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A_A1_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A_A1_P51C)] ->
    ro_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> ro_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (y11 y13 y14 : word), Z.land (mv_bits w) 1 <> 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz DO) y11 (wz DI) y13 y14 x15 x16 x17
                                 x18 x19 x20 x20 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_C2) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y11 y13 y14 : word), Z.land (mv_bits w) 1 = 0 ->
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz DO) y11 (wz DI) y13 y14 x15 x16 x17
                                 x18 x19 x20 x20 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_A1_C) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_A1_T2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI BR NR RV FV DIR DOR S0 S1H C464 C448 CI CO R464 R448 RIMG KB1 KB0.
    unfold A_A1_T2, A_A1_C, A_A1_C2, A_A1_P514, A_A1_P51C, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LB : 0 <= Z.land (mv_bits w) 1 < 2).
    { pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E1. change (Z.ones 1) with 1 in E1. rewrite E1.
      change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. }
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* mv s5,s4 ; lw a1,580(s10) the count ; lw a3,576(s10) the bits *)
    zstep.
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
    (* ld a0,472(s1) ; ld a0,28(a0) sc_out ; ld a2,488(s1) ; ld a2,4(a2) sc_in *)
    zstep. zstep. zstep. zstep.
    (* add a1,a1,-1 ; and a4,a3,1 ; srlw a3,a3,1 *)
    zstep. zstep. zstep.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
    (* sw a3,576(s10) ; sw a1,580(s10) ; bnez a4 *)
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in KB1, KB0 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [B0|B1].
    - brF_f G. try clear G.
      eapply KB0; [exact B0| vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t G. try clear G.
      eapply KB1; [exact B1| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.
End Seg.
