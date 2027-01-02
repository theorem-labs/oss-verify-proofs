(*                      (                 ; api r2          ASAN+UBSAN, pin                     , lps         ): the MACHINE
   WALK of row AU_V6_SUB6 (AVStmts.V_check_stmtA 7, the VM check "alloc", statement                              ), footprint
   form (LibA/ExecF.evtF over DAUImg.psegs, DUA/Sp/FpKitA last), over ASpInv.lregsA (V = s10, s8 = 1). WALK FIRST (    ).
   Template:              's AU_V2_SUB0_wF (f4a33e12, the digest check: same note / compare / fail-tail shape) and the UBSan
   twin              's U_V6_SUB6_walk.tr_V7 (        ); 11-15 route P_tr_Vc.v:224 tr_V7. Every out-of-line call ends a lemma
   at the callee with ra fixed (tramp_alloc_count:                             ; dsl_u32: sites/au/dsl_u32_specA_r2;
   dsl_vnote x2: the AU note site). AU code (            dis/target_run.rel.dis):
     target_run+0x252c jal tramp_alloc_count (ra +0x2530)
     target_run+0x2530 ld a1,16(s10) (pc) ; ld a2,32(s10) (frame_end) ; sub a2 = avail ; li a1,3 ; bltu a1,a2 -> +0x27e4 ;
                       a1 = .str.29 (auipc / add) ; +0x254c (= AVStmts.A_V_NOTE_FAIL): mv a0,s10 ; jal dsl_vnote (ra +0x2554)
     target_run+0x27e4 lw a1,140(s10) (V.alloc_base) ; subw a0,a0,a1 ; sll 32 ; srl s2 (got = (count - base) mod 2^32) ;
                       mv a0,s10 ; jal dsl_u32 (ra +0x27fc)
     target_run+0x27fc mv s3,a0 (want) ; beq a0,s2 -> +0x3080 (a4 = .str.7, pass) ; else a4 = .str.8 (FAIL), j +0x3088 ;
                       +0x3088 a1 = .str.30 ; mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; jal dsl_vnote (ra +0x30a0)
     then the shared pieces: +0x2554 j the fail tail; +0x30a0 beq s3,s2 -> the join | j the fail tail (             's
     AU_tr_VSJ / AU_tr_VCMP1, the shared VM-frame home           ).
   No sanitizer site on this arm (         ub 0, asan 0). Strings by AddrAU name, resolved from the auipc / add pairs
   (                             ): .str.29 = AddrAU.d___str__29, .str.30 = AddrAU.d___str__30, pass / FAIL =
   AddrAU.d_dsl____str__7 / d_dsl____str__8. Symbol plus offset only.
   EDITION 2 (                 ; SUPERSEDES edition 1             ): AU_tr_V7c's short exit stops at AVStmts.A_V_NOTE_FAIL
   (target_run+0x254c, a1 = .str.29, a0 free), the entry of AVfr_lib.T_shortA (the short line + the fail tail), instead of
   at dsl_vnote. The proof is D17b/DUAU/Tr2/Pf/AU_V6_SUB6_proof.v. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the arm's return points (target_run + offset); the two shared ones are              's AU_TR_VSJ / AU_TR_VCMP1 values *)
Definition AU_TR_V7R : Z := (addr! (AddrAU.f_target_run + 0x2530)).    (** after jal tramp_alloc_count *)
Definition AU_TR_V7U : Z := (addr! (AddrAU.f_target_run + 0x27fc)).    (** after jal dsl_u32 (want) *)
Definition AU_TR_V7SJ : Z := (addr! (AddrAU.f_target_run + 0x2554)).   (** after the short line's note: j the fail tail *)
Definition AU_TR_V7CMP : Z := (addr! (AddrAU.f_target_run + 0x30a0)).  (** after the want/got note: beq s3,s2 *)
Definition au7_pf_str (ok : bool) : Z := if ok then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8.

(** ** "(unsigned)(count - alloc_base)" as zstep leaves it: subw, then sll 32 / srl 32. Image-free lemmas proved locally
    under their names (RULING    ): swrap32_mod32 / mod64_mod32 / subw_mod32 as       D17b/DU/Tr2/Pf/U_S06_VOP_wH.v
    l.222-235 (             ); land_ones64 / land_ones32 / subw_land32 as the UBSan twin's U_V6_SUB6_walk (             ) *)
Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Lemma mod64_mod32 : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Lemma subw_mod32 : forall n ab, bv_unsigned (Z_to_bv 64 (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab))))) mod 2^32 = (n - ab) mod 2^32.
Proof.
  intros n ab. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32, swrap32_mod32.
  rewrite Zminus_mod. rewrite mod64_mod32, swrap32_mod32, mod64_mod32. rewrite <- Zminus_mod. reflexivity.
Qed.
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma land_ones32 : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma subw_land32 : forall n ab, Z.land (Z.land (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (n - ab) mod 2^32.
Proof.
  intros n ab. rewrite land_ones32, land_ones64. rewrite <- (unsigned_lit_wrap (bv_swrap 32 _)). apply subw_mod32.
Qed.

Ltac au20_show tag :=
  idtac "AU20-PROBE"; idtac tag;
  lazymatch goal with |- ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end.
Ltac au20_probe tag := au20_show tag; fail 1.

Section TrAUV7.
  Context {rc : runConstT}.

  (** [AU_tr_V7] the alloc check's entry AVStmts.A_V_ALLOC (+0x252c): jal tramp_alloc_count (ra +0x2530) *)
  Lemma AU_tr_V7 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V7R) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  x18 x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_tramp_alloc_count) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_ALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold ASpInv.lregsA in *. unfold AVStmts.A_V_ALLOC.
    zstep. unfold AU_TR_V7R in K. first [ exact K | au20_probe 71 ].
  Qed.

  (** [AU_tr_V7c] +0x2530 (a0 = the schedule count n): short (avail <= 3) -> a1 = .str.29 at AVStmts.A_V_NOTE_FAIL (+0x254c,
      AVfr_lib.T_shortA's entry); else got := (n - alloc_base) mod 2^32 -> s2 and the u32 read at dsl_u32 (ra +0x27fc).
      (Edition 2,                   the short branch stops at A_V_NOTE_FAIL; edition 1          went on to dsl_vnote.) *)
  Lemma AU_tr_V7c : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE n : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    mv_pc v <= mv_frame_end v -> rng RNG (ArmStmtA.V_A F) VSIZE -> 0 <= n < 2^31 ->
    (mv_frame_end v - mv_pc v <= 3 ->
       forall (y10 : word),
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 y10
                                     (Z_to_bv 64 AddrAU.d___str__29) (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x13 x14 x15 x16 x17
                                     x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AVStmts.A_V_NOTE_FAIL) fc None m (seg_rom psegs))) ->
    (3 < mv_frame_end v - mv_pc v ->
       forall (y11 : word),
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V7U) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     y11 (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x13 x14 x15 x16 x17
                                     (Z_to_bv 64 ((n - mv_alloc_base v) mod 2^32)) x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_V7R) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF LE RV NR KS KL. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3.
    unfold zu64, zu32 in R1, R2, R3.
    unfold AU_TR_V7R. vat_open V0.
    (* ld a1,16(s10) (pc) ; ld a2,32(s10) (frame_end) ; sub a2,a2,a1 ; li a1,3 ; bltu a1,a2 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 3) as [LE3|GT3].
    - brF_f Br. clear Br.
      (* auipc a0 ; add a1,a0,.str.29 ; then +0x254c = AVStmts.A_V_NOTE_FAIL (AVfr_lib.T_shortA's entry: mv a0,s10 ;
         jal dsl_vnote ; the fail tail) *)
      zstep. zstep. unfold AVStmts.A_V_NOTE_FAIL in KS. first [ eapply (KS LE3) | au20_probe 72 ].
    - brF_t Br. clear Br.
      (* +0x27e4: lw a1,140(s10) ; subw a0,a0,a1 ; sll a0,a0,32 ; srl s2,a0,32 ; mv a0,s10 ; jal dsl_u32 *)
      zstep. zstep. zstep. zstep. zstep. zstep. rewrite subw_land32.
      unfold AU_TR_V7U in KL. first [ eapply (KL GT3) | au20_probe 73 ].
  Qed.

  (** [AU_tr_V7u] +0x27fc (a0 = want, s2 = got): s3 := want ; a4 = pass / FAIL ; a1 = .str.30 ; a0 = V ; a2 = want ;
      a3 = got ; jal dsl_vnote (ra +0x30a0) *)
  Lemma AU_tr_V7u : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V7CMP) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                  (Z_to_bv 64 AddrAU.d___str__30) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                  (Z_to_bv 64 (au7_pf_str (want =? got))) x15 x16 x17 (Z_to_bv 64 got) (Z_to_bv 64 want)
                                  x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 want) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 got) x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_V7U) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RW RG K. unfold ASpInv.lregsA in *. unfold AU_TR_V7U.
    unfold au7_pf_str in K.
    (* mv s3,a0 ; beq a0,s2 *)
    zstep. zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t Br. clear Br. (* +0x3080 a4 = pass ; +0x3088 a1 ; mv ; mv ; mv ; jal *)
      do 8 zstep. unfold AU_TR_V7CMP in K. first [ exact K | au20_probe 74 ].
    - brF_f Br. clear Br. (* +0x2804 a4 = FAIL ; j +0x3088 ; a1 ; mv ; mv ; mv ; jal *)
      do 9 zstep. unfold AU_TR_V7CMP in K. first [ exact K | au20_probe 75 ].
  Qed.
End TrAUV7.
