(*                      (             ,     ): the machine pieces of ARM 26 (OP_CHECKSUM) inlined in target_run on the r2
   ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model (LibA.ExecF.evtF), between the
   calls (as          's AU_A17_walk),                r2 UBSan walk (                       , the 11-15 plain P_cksumO_head shape;
   11-15 AU route Both/DUA/Sp/A26_segA, A26_callsA in                      , RULING     ) by symbol plus offset. Used by the
   row proof Pf.AU_A26_proof (             ), with the call contracts of sites/au/CkCallA_r2.
   The pieces (Section Seg; Variables only, NO Section hypothesis; the frame facts are the explicit premise au26_ctx):
     au26_e (+0x21e8), au26_b0 b1 b2 (+0x220c, +0x2218, +0x2224), au26_c1 (+0x2254), au26_st0 (the five stores + null calls),
     au26_ld (the four data calls), au26_g1 (+0x22fc guard 1), au26_c12 c13 c14 (+0x2328, +0x233c, +0x234c), au26_g2 (+0x2360
     guard 2), au26_c16 .. c20 (+0x2390 .. +0x23e4, the combines, the agree word, note 1), au26_n1 n2 (+0x2438, +0x2458, notes 2
     and 3), au26_l (+0x2480 -> +0x28d4 -> the accounting +0x35f0).
   The r2 AU listing (          dis/au_target_run.dis, target_run+0x21e8 .. +0x2480, +0x28d4 .. +0x28e4):
     +0x21e8 sc_in := A_SCI_BASE(slot 440) + 1192 ; NULL -> +0x35ec (SKIP, not taken) ; op -> slot 360 ; stage_bytes(V, sc_in, 0x2000, 1)
     +0x220c s5 := n ; dsl_u8(V) ; +0x2218 s3 := lo ; dsl_u8(V) ; +0x2224 cut := (hi << 8 | lo) remuw (n + 1) -> s4 ; adler32(0,0,0)
     +0x2254 .. +0x23e4 the twenty checksum calls (slots 168, 160, 144, 152, 232, 136, 112, 120, 128; two UBSan pointer guards on
            sc_in + cut at +0x2300, +0x2364 to the trap +0x3df4, not taken)
     +0x23e4 the agree word ; note 1 (d___str__74) ; +0x2438 note 2 (d___str__75) ; +0x2458 note 3 (d___str__76)
     +0x2480 j +0x28d4 ; rc := 0 (s4) ; s5 := slot 368 ; s8 := 1 ; s6 := slot 360 (op) ; j +0x35f0 (the accounting, row AU_H1_ACCT)
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA,         ): s1 = sp = the slot base, s10 = V, s6 = op at the entry.
   Strings by content (    ;                              ): "checksum n=.." = AddrAU.d___str__74, "  adler_z=.." = d___str__75,
   "  crc_z=.." = d___str__76. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU26_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x21e8)).   (** = ArmStmtA.A_ARM_ENTRY 26 *)
Definition AU26_RET_ST : Z := (addr! (AddrAU.f_target_run + 0x220c)).
Definition AU26_RET_U1 : Z := (addr! (AddrAU.f_target_run + 0x2218)).
Definition AU26_RET_U2 : Z := (addr! (AddrAU.f_target_run + 0x2224)).
Definition AU26_R1 : Z := (addr! (AddrAU.f_target_run + 0x2254)).
Definition AU26_R2 : Z := (addr! (AddrAU.f_target_run + 0x2268)).
Definition AU26_R3 : Z := (addr! (AddrAU.f_target_run + 0x227c)).
Definition AU26_R4 : Z := (addr! (AddrAU.f_target_run + 0x2288)).
Definition AU26_R5 : Z := (addr! (AddrAU.f_target_run + 0x229c)).
Definition AU26_R6 : Z := (addr! (AddrAU.f_target_run + 0x22a8)).
Definition AU26_R7 : Z := (addr! (AddrAU.f_target_run + 0x22bc)).
Definition AU26_R8 : Z := (addr! (AddrAU.f_target_run + 0x22c8)).
Definition AU26_R9 : Z := (addr! (AddrAU.f_target_run + 0x22dc)).
Definition AU26_R10 : Z := (addr! (AddrAU.f_target_run + 0x22e8)).
Definition AU26_R11 : Z := (addr! (AddrAU.f_target_run + 0x22fc)).
Definition AU26_R12 : Z := (addr! (AddrAU.f_target_run + 0x2328)).
Definition AU26_R13 : Z := (addr! (AddrAU.f_target_run + 0x233c)).
Definition AU26_R14 : Z := (addr! (AddrAU.f_target_run + 0x234c)).
Definition AU26_R15 : Z := (addr! (AddrAU.f_target_run + 0x2360)).
Definition AU26_R16 : Z := (addr! (AddrAU.f_target_run + 0x2390)).
Definition AU26_R17 : Z := (addr! (AddrAU.f_target_run + 0x23a8)).
Definition AU26_R18 : Z := (addr! (AddrAU.f_target_run + 0x23bc)).
Definition AU26_R19 : Z := (addr! (AddrAU.f_target_run + 0x23d0)).
Definition AU26_R20 : Z := (addr! (AddrAU.f_target_run + 0x23e4)).
Definition AU26_RET_N1 : Z := (addr! (AddrAU.f_target_run + 0x2438)).
Definition AU26_RET_N2 : Z := (addr! (AddrAU.f_target_run + 0x2458)).
Definition AU26_RET_N3 : Z := (addr! (AddrAU.f_target_run + 0x2480)).
Definition AU26_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35f0)).
Definition AU26_FMT1 : Z := AddrAU.d___str__74.   (** "checksum n=.." (note 1) *)
Definition AU26_FMT2 : Z := AddrAU.d___str__75.   (** "  adler_z=.." (note 2) *)
Definition AU26_FMT3 : Z := AddrAU.d___str__76.   (** "  crc_z=.." (note 3) *)

(** the two bytes as one value (          U_A26_walk1 lor_shl8*, RULING    ) *)
Lemma lor_shl8AU : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.shiftl hi 8) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by lia. lia.
Qed.
Lemma lor_shl8LAU : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite (Z.mod_small (Z.shiftl hi 8)); [apply lor_shl8AU; lia|].
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia.
Qed.
(** the agree word (          U_A26_walk1 agree_wordU26; the same grouping on AU) *)
Lemma agree_wordAU : forall a c ac cc cg : Z, 0 <= a -> 0 <= c -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  (Z.lor (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a ac)) (Z.lxor c cc)) (Z.lxor c cg) <? 1)
  = ((a =? ac) && (c =? cc) && (c =? cg))%bool.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg.
  set (x := Z.lor _ _).
  assert (NN : 0 <= x) by (subst x; repeat (apply Z.lor_nonneg; split); apply Z.lxor_nonneg; lia).
  assert (IFF : x = 0 <-> (a = ac /\ c = cc /\ c = cg)).
  { subst x. replace (Z.lxor a a) with 0 by (symmetry; apply Z.lxor_nilpotent).
    replace (Z.lxor c c) with 0 by (symmetry; apply Z.lxor_nilpotent).
    rewrite !Z.lor_0_l. rewrite !Z.lor_eq_0_iff, !Z.lxor_eq_0_iff. tauto. }
  destruct (Z.eqb_spec a ac) as [E1|N1]; destruct (Z.eqb_spec c cc) as [E2|N2]; destruct (Z.eqb_spec c cg) as [E3|N3]; cbn [andb].
  1: { apply Z.ltb_lt. enough (x = 0) by lia. apply IFF. tauto. }
  all: apply Z.ltb_ge; enough (x <> 0) by lia; intros E; apply IFF in E; tauto.
Qed.


(** the context every piece takes as ONE explicit premise (no Section hypotheses): the slot base and the sc_in static in range,
    sc_in nonzero, and the footprint covering the slot run [SP, SP + 480) and the sc_in word (every access is checked against
    an [rng] fact by LibA/StepF's zstep) *)
Definition au26_ctx (RNG : LibA.ExecF.footprint) (SP SCI D : Z) : Prop :=
  0 <= SP /\ SP + 480 <= 2^64 /\ 0 <= SCI /\ SCI + 1200 <= 2^64 /\ 0 < D /\ D + 8192 < 2^64
  /\ LibA.ExecF.rng RNG SP 480 /\ LibA.ExecF.rng RNG (SCI + 1192) 8.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SCI D : Z).

  (** [au26_e] +0x21e8: a0 := slot 440 (A_SCI_BASE) ; a1 := sc_in ; bnez (taken: sc_in <> 0) ; slot 360 := op ;
      stage_bytes(V, sc_in, 0x2000, 1) *)
  Lemma au26_e : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (op : Z) (w0 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= op < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] -> rw_cells psegs m (SP + 360) [C8 w0] ->
    (forall m', munch [(SP + 360, SP + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 360) [C8 (wz op)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_ST) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz D) (wz 8192) (wz 1) x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz op) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz op) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX OPR MI S440 SCC S360 K. unfold AU26_ENTRY, AU26_RET_ST in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    pose proof (munch_refl [(SP + 360, SP + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,440(s1) ; ld a1,1192(a0) ; bnez a1 *)
    zstep. zstep. zstep. brF_t B1. try clear B1.
    (* sd s6,360(s1) ; lui a2,0x2 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
    zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [au26_b0] +0x220c: s5 := n ; dsl_u8(V) *)
  Lemma au26_b0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_U1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz n) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_ST) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold AU26_RET_ST, AU26_RET_U1 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au26_b1] +0x2218: s3 := lo ; dsl_u8(V) *)
  Lemma au26_b1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (lo : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_U2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz lo) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz lo) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_U1) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold AU26_RET_U1, AU26_RET_U2 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au26_b2] +0x2224: the cut ((hi << 8 | lo) remuw (n + 1), n <        ) -> s4 ; adler32(0, NULL, 0) *)
  Lemma au26_b2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n lo hi : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= n <= 8192 -> 0 <= lo < 256 -> 0 <= hi < 256 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                              x18 (wz lo) (wz ((lo + 256 * hi) mod (n + 1))) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_adler32) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz hi) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz lo) x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_U2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR LOR HIR K. unfold AU26_RET_U2, AU26_R1 in *.
    (* lui a2,0x10 ; mv a1,s5 ; bltu s5,a2 (taken) *)
    zstep. zstep. zstep. brF_t B. try clear B.
    (* sll a0,a0,8 ; or a0,a0,s3 *)
    zstep. zstep.
    first [ rewrite (lor_shl8LAU lo hi) by lia | rewrite (lor_shl8AU lo hi) by lia
          | rewrite (shl_mod64_small hi 8) by lia; rewrite (lor_pow2 8 lo hi) by lia; replace (lo + hi * 2^8) with (lo + 256 * hi) by lia ].
    (* add a1,a1,1 ; remuw s4,a0,a1 *)
    zstep. zstep.
    rewrite (H_bounded.v_remuw_small (lo + 256 * hi) (n + 1)) by lia.
    (* li a0,0 ; li a1,0 ; li a2,0 ; jal adler32 *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [au26_c1] +0x2254 (a0 = adler32(0,0,0)): s2 := slot 440 ; a1 := sc_in ; s3 := sext.w n ; a2 := s3 ; adler32 *)
  Lemma au26_c1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n r : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= n <= 8192 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) (wz D) (wz n) x13 x14 x15 x16 x17
                              (wz SCI) (wz n) x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_adler32) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX NR MI S440 SCC K. unfold AU26_R1, AU26_R2 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* ld s2,440(s1) ; ld a1,1192(s2) ; sext.w s3,s5 ; mv a2,s3 ; jal adler32 *)
    zstep. zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_id n) by lia. zstep. zstep. exact K.
  Qed.

  (** a call's result stored to a slot, then [li a0,0 ; li a1,0 ; li a2,0 ; jal f] (the null call): +0x2268 (slot 168, adler32_z),
      +0x2288 (slot 160, crc32), +0x22a8 (slot 144, crc32_z), +0x22c8 (slot 152, adler32), +0x22e8 (slot 232, adler32) *)
  Lemma au26_st0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra fn off r : Z) (w0 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, fn, off) = (AU26_R2, AU26_R3, AddrAU.f_adler32_z, 168) \/ (pc, ra, fn, off) = (AU26_R4, AU26_R5, AddrAU.f_crc32, 160)
    \/ (pc, ra, fn, off) = (AU26_R6, AU26_R7, AddrAU.f_crc32_z, 144) \/ (pc, ra, fn, off) = (AU26_R8, AU26_R9, AddrAU.f_adler32, 152)
    \/ (pc, ra, fn, off) = (AU26_R10, AU26_R11, AddrAU.f_adler32, 232) ->
    au26_ctx RNG SP SCI D -> 0 <= r < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + off) [C8 w0] ->
    (forall m', munch [(SP + off, SP + off + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + off) [C8 (wz r)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz fn) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX RR MI SC K.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    pose proof (munch_refl [(SP + off, SP + off + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    destruct CASE as [E|[E|[E|[E|E]]]]; injection E as -> -> -> ->;
      unfold AU26_R2, AU26_R3, AU26_R4, AU26_R5, AU26_R6, AU26_R7, AU26_R8, AU26_R9, AU26_R10, AU26_R11 in *;
      zstep; zstep; zstep; zstep; zstep; eapply K; eassumption.
  Qed.

  (** a data call's arguments [ld a1,1192(s2) ; mv a2,rX ; jal f] with s2 = A_SCI_BASE: +0x227c (adler32_z, n in s5),
      +0x229c (crc32, n in s3), +0x22bc (crc32_z, n in s5), +0x22dc (adler32, cut in s4) *)
  Lemma au26_ld : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra fn len r : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, fn, wz len) = (AU26_R3, AU26_R4, AddrAU.f_adler32_z, x21) \/ (pc, ra, fn, wz len) = (AU26_R5, AU26_R6, AddrAU.f_crc32, x19)
    \/ (pc, ra, fn, wz len) = (AU26_R7, AU26_R8, AddrAU.f_crc32_z, x21) \/ (pc, ra, fn, wz len) = (AU26_R9, AU26_R10, AddrAU.f_adler32, x20) ->
    au26_ctx RNG SP SCI D -> mem_inv psegs m -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) (wz D) (wz len) x13 x14 x15 x16 x17
                              (wz SCI) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz fn) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) x11 x12 x13 x14 x15 x16 x17
                              (wz SCI) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX MI SCC K.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    destruct CASE as [E|[E|[E|E]]]; injection E as -> -> -> EL; subst;
      unfold AU26_R3, AU26_R4, AU26_R5, AU26_R6, AU26_R7, AU26_R8, AU26_R9, AU26_R10 in *;
      zstep; zstep; zstep; exact K.
  Qed.

  (** the UBSan pointer guard on sc_in + cut (to the trap +0x3df4 when it fails; not taken) and the second half's call:
      +0x22fc [ld a2,1192(s2) ; add a1,a2,s4 ; bgeu ; snez ; seqz ; xor ; bnez ; subw a2,s5,s4 ; jal adler32] *)
  Lemma au26_g1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n cut r : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= cut <= n -> n <= 8192 -> mem_inv psegs m -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    (forall y13, LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R12) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) (wz (D + cut)) (wz (n - cut)) y13 x14 x15 x16 x17
                              (wz SCI) x19 (wz cut) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_adler32) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz r) x11 x12 x13 x14 x15 x16 x17
                              (wz SCI) x19 (wz cut) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R11) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX CR NB MI SCC K. unfold AU26_R11, AU26_R12 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* ld a2,1192(s2) ; add a1,a2,s4 ; bgeu a1,a2 (taken) *)
    zstep. zstep. zstep. brF_t G1. try clear G1.
    (* snez a2,a2 ; seqz a3,a1 ; xor a2,a2,a3 ; bnez a2 (taken) *)
    zstep. zstep. zstep.
    rewrite (ptr_guard_xor D (D + cut)) by lia.
    zstep. brF_t G2. try clear G2.
    (* subw a2,s5,s4 ; jal adler32 *)
    zstep. rewrite ?(swrap32_id (n - cut)) by lia. zstep.
    eapply K.
  Qed.

  (** [au26_c12] +0x2328 (a0 = the second half's adler32): s3 := a0 ; crc32(0, NULL, 0) *)
  Lemma au26_c12 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R13) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                              x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_crc32) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R12) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU26_R12, AU26_R13 in *.
    (* mv s3,a0 ; li a0,0 ; li a1,0 ; li a2,0 ; jal crc32 *)
    do 5 zstep. exact K.
  Qed.

  (** [au26_c13] +0x233c: s2 := slot 440 ; a1 := sc_in ; a2 := s4 (cut) ; crc32 *)
  Lemma au26_c13 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R14) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 (wz D) x20 x13 x14 x15 x16 x17
                              (wz SCI) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_crc32) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R13) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S440 SCC K. unfold AU26_R13, AU26_R14 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* ld s2,440(s1) ; ld a1,1192(s2) ; mv a2,s4 ; jal crc32 *)
    do 4 zstep. exact K.
  Qed.

  (** [au26_c14] +0x234c (a0 = the first half's crc32): s6 := a0 ; crc32(0, NULL, 0) *)
  Lemma au26_c14 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R15) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x10 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_crc32) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R14) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU26_R14, AU26_R15 in *.
    (* mv s6,a0 ; li a0,0 ; li a1,0 ; li a2,0 ; jal crc32 *)
    do 5 zstep. exact K.
  Qed.

  (** [au26_g2] +0x2360: the second UBSan pointer guard on sc_in + cut (to the trap +0x3df4 when it fails; not taken) and the
      second half's crc32: [ld a2,1192(s2) ; add a1,a2,s4 ; bgeu ; snez ; seqz ; xor ; bnez ; sub s9,s5,s4 ; sext.w a2,s9 ; jal] *)
  Lemma au26_g2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n cut : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= cut <= n -> n <= 8192 -> mem_inv psegs m -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    (forall y13, LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R16) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 (wz (D + cut)) (wz (n - cut)) y13
                              x14 x15 x16 x17 (wz SCI) x19 (wz cut) (wz n) x22 x23 x24 (wz (n - cut)) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_crc32) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz SCI) x19 (wz cut) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R15) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX CR NB MI SCC K. unfold AU26_R15, AU26_R16 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* ld a2,1192(s2) ; add a1,a2,s4 ; bgeu a1,a2 (taken) *)
    zstep. zstep. zstep. brF_t G1. try clear G1.
    (* snez a2,a2 ; seqz a3,a1 ; xor a2,a2,a3 ; bnez a2 (taken) *)
    zstep. zstep. zstep.
    rewrite (ptr_guard_xor D (D + cut)) by lia.
    zstep. brF_t G2. try clear G2.
    (* sub s9,s5,s4 ; sext.w a2,s9 ; jal crc32 *)
    zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_id (n - cut)) by lia. zstep.
    eapply K.
  Qed.

  (** [au26_c16] +0x2390 (a0 = the second half's crc32): s8 := a0 ; a0 := slot 232 (the first half's adler32) ;
      slot 136 := s3 (the second half's adler32) ; a1 := s3 ; a2 := s9 (n - cut) ; adler32_combine *)
  Lemma au26_c16 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (a1h h : Z) (w136 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= h < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 232) [C8 (wz a1h)] -> rw_cells psegs m (SP + 136) [C8 w136] ->
    (forall m', munch [(SP + 136, SP + 144)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 136) [C8 (wz h)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R17) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz a1h) (wz h) x25 x13 x14 x15 x16 x17
                                 x18 (wz h) x20 x21 x22 x23 x10 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_adler32_combine) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz h) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R16) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HR MI S232 S136 K. unfold AU26_R16, AU26_R17 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    pose proof (munch_refl [(SP + 136, SP + 144)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s8,a0 ; ld a0,232(s1) ; sd s3,136(s1) ; mv a1,s3 ; mv a2,s9 ; jal adler32_combine *)
    do 6 zstep. eapply K; eassumption.
  Qed.

  (** [au26_c17] +0x23a8 (a0 = the combined adler32): s3 := a0 ; crc32_combine(s6, s8, s9) *)
  Lemma au26_c17 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R18) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x22 x24 x25 x13 x14 x15 x16 x17
                              x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_crc32_combine) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R17) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU26_R17, AU26_R18 in *.
    (* mv s3,a0 ; mv a0,s6 ; mv a1,s8 ; mv a2,s9 ; jal crc32_combine *)
    do 5 zstep. exact K.
  Qed.

  (** [au26_c18] +0x23bc (a0 = the combined crc32): slot 112 := s5 (n) ; slot 120 := s4 (cut) ; s4 := a0 ;
      crc32_combine_gen(s9) *)
  Lemma au26_c18 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n cut : Z) (w112 w120 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= n < 2^64 -> 0 <= cut < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 112) [C8 w112] -> rw_cells psegs m (SP + 120) [C8 w120] ->
    (forall m', munch [(SP + 112, SP + 120); (SP + 120, SP + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SP + 112) [C8 (wz n)] -> rw_cells psegs m' (SP + 120) [C8 (wz cut)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R19) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x25 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x10 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_crc32_combine_gen) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz cut) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R18) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX NR CR MI S112 S120 K. unfold AU26_R18, AU26_R19 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    pose proof (munch_refl [(SP + 112, SP + 120); (SP + 120, SP + 128)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s5,112(s1) ; sd s4,120(s1) ; mv s4,a0 ; mv a0,s9 ; jal crc32_combine_gen *)
    do 5 zstep. eapply K; eassumption.
  Qed.

  (** [au26_c19] +0x23d0 (a0 = the combine operator): a2 := a0 ; slot 128 := a0 ; crc32_combine_op(s6, s8, op) *)
  Lemma au26_c19 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (op : Z) (w128 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= op < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 128) [C8 w128] ->
    (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 128) [C8 (wz op)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R20) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x22 x24 (wz op) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_crc32_combine_op) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz op) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R19) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX OPR MI S128 K. unfold AU26_R19, AU26_R20 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a2,a0 ; sd a0,128(s1) ; mv a0,s6 ; mv a1,s8 ; jal crc32_combine_op *)
    do 5 zstep. eapply K; eassumption.
  Qed.

  (** [au26_c20] +0x23e4 (a0 = crc32_combine_op's): s9 := a0 ; the agree word over the slots 168, 160 (adler32 / adler32_z,
      both a), 152, 144 (crc32_z / crc32, both c) and s3 (ac), s4 (cc), s9 (cg) ; note 1:
      dsl_note(V, "checksum n=..", n (slot 112), cut (slot 120), a, c, agree) *)
  Lemma au26_c20 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n cut a c ac cc cg : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> 0 <= a < 2^64 -> 0 <= c < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (SP + 168) [C8 (wz a)] -> rw_cells psegs m (SP + 160) [C8 (wz a)] ->
    rw_cells psegs m (SP + 152) [C8 (wz c)] -> rw_cells psegs m (SP + 144) [C8 (wz c)] ->
    rw_cells psegs m (SP + 112) [C8 (wz n)] -> rw_cells psegs m (SP + 120) [C8 (wz cut)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_N1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU26_FMT1) (wz n) (wz cut)
                              (wz a) (wz c) (wz (Z.b2z ((a =? ac) && (c =? cc) && (c =? cg))%bool)) x17
                              (wz c) (wz ac) (wz cc) (wz a) x22 x23 x24 (wz cg) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz cg) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz ac) (wz cc) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_R20) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX Ra Rc Rac Rcc Rcg MI S168 S160 S152 S144 S112 S120 K.
    unfold AU26_R20, AU26_RET_N1, AU26_FMT1 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* mv s9,a0 ; ld a4,168(s1) ; ld s5,160(s1) ; xor a0,a4,s5 ; ld s2,152(s1) ; ld a5,144(s1) ; xor a1,a5,s2 ; or a0,a0,a1 ;
       xor a1,a4,s3 ; or a0,a0,a1 ; xor a1,a5,s4 ; or a0,a0,a1 ; xor a1,a5,s9 ; or a0,a0,a1 ; seqz a6,a0 *)
    do 15 zstep.
    rewrite (agree_wordAU a c ac cc cg) by lia.
    (* auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; ld a2,112(s1) ; ld a3,120(s1) ; jal dsl_note *)
    do 6 zstep. exact K.
  Qed.

  (** [au26_n1] +0x2438: note 2: dsl_note(V, "  adler_z=..", s5 (adler32_z's), slot 232 (first half), slot 136 (second half),
      s3 (combined)) *)
  Lemma au26_n1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (a1h a2h : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> mem_inv psegs m ->
    rw_cells psegs m (SP + 232) [C8 (wz a1h)] -> rw_cells psegs m (SP + 136) [C8 (wz a2h)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_N2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU26_FMT2) x21 (wz a1h) (wz a2h)
                              x19 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_N1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S232 S136 K. unfold AU26_RET_N1, AU26_RET_N2, AU26_FMT2 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s5 ; ld a3,232(s1) ; ld a4,136(s1) ; mv a5,s3 ; jal dsl_note *)
    do 8 zstep. exact K.
  Qed.

  (** [au26_n2] +0x2458: note 3: dsl_note(V, "  crc_z=..", s2 (crc32_z's), s6, s8 (the halves), s4 (combined),
      slot 128 (the operator), s9 (combine_op's)) *)
  Lemma au26_n2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (op : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> mem_inv psegs m -> rw_cells psegs m (SP + 128) [C8 (wz op)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_N3) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU26_FMT3) x18 x22 x24 x20 (wz op) x25
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_N2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S128 K. unfold AU26_RET_N2, AU26_RET_N3, AU26_FMT3 in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s2 ; mv a3,s6 ; mv a4,s8 ; mv a5,s4 ; ld a6,128(s1) ; mv a7,s9 ; jal dsl_note *)
    do 10 zstep. exact K.
  Qed.

  (** [au26_l] +0x2480: j +0x28d4 ; rc := 0 (s4) ; s5 := slot 368 ; s8 := 1 ; s6 := slot 360 (op) ; j +0x35f0 (the accounting) *)
  Lemma au26_l : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (op v368 : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> mem_inv psegs m ->
    rw_cells psegs m (SP + 368) [C8 (wz v368)] -> rw_cells psegs m (SP + 360) [C8 (wz op)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 0) (wz v368) (wz op) x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_ACCT) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU26_RET_N3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S368 S360 K. unfold AU26_RET_N3, AU26_ACCT in *.
    destruct CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RD).
    (* j +0x28d4 ; li s4,0 ; ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35f0 *)
    do 6 zstep. exact K.
  Qed.
End Seg.
