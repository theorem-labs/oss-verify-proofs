(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib CkZAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag PA_model PA_lib PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_stageS PA_a26S.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A26_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S stage_siteS_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import CkCallDP_r2 note_siteGS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Lemma l26_1_len : forall nz cut a c g,
  1 <= zlength (s"checksum n=" ++ udecZ nz ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ DslZlib.hex8 a ++ s" crc=" ++ DslZlib.hex8 c
                ++ s" agree=" ++ sdecZ g ++ nl) <= 239.
Proof. intros. line_len. Qed.
Lemma l26_2_len : forall az a1 a2 ac,
  1 <= zlength (s"  adler_z=" ++ DslZlib.hex8 az ++ s" a1=" ++ DslZlib.hex8 a1 ++ s" a2=" ++ DslZlib.hex8 a2 ++ s" comb=" ++ DslZlib.hex8 ac ++ nl) <= 239.
Proof. intros. line_len. Qed.
Lemma l26_3_len : forall cz c1 c2 cc gen cg,
  1 <= zlength (s"  crc_z=" ++ DslZlib.hex8 cz ++ s" c1=" ++ DslZlib.hex8 c1 ++ s" c2=" ++ DslZlib.hex8 c2 ++ s" comb=" ++ DslZlib.hex8 cc
                ++ s" gen=" ++ DslZlib.hex8 gen ++ s" op=" ++ DslZlib.hex8 cg ++ nl) <= 239.
Proof. intros. line_len. Qed.
 
Local Ltac lu26 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

Lemma cs_mapC8_26 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Local Ltac spill26 MI :=
  let ms := fresh "ms" in let R := fresh "RS" in let MUs := fresh "MUs" in let WMs := fresh "WMs" in let MIs := fresh "MIs" in
  intros ms R MUs WMs MIs;
  lazymatch type of MUs with
  | munch _ ?m0 _ =>
      transport_after_call psegsS m0 ms MUs WMs; clear MUs WMs;
      try match goal with H : mem_inv psegsS m0 |- _ => clear H end;
      try clear m0
  end;
  rename MIs into MI.

Section Calls26S.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Hypothesis CK : ck_callDP_r2.

  

  Lemma crc32_combine_evtRS : forall (res : Z) (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine crc1 crc2 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    mem_inv psegsS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsS m lo usp -> AddrPS.img_hi <= lo -> lo <= usp ->
    evt psegsS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegsS)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine CK). Qed.

  Lemma crc32_combine_gen_evtRS : forall (res : Z) (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_gen len2 ->
    0 <= len2 < 2 ^ 63 ->
    mem_inv psegsS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsS m lo usp -> AddrPS.img_hi <= lo -> lo <= usp ->
    evt psegsS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegsS)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine_gen CK). Qed.

  Lemma crc32_combine_op_evtRS : forall (res : Z) (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_op crc1 crc2 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    mem_inv psegsS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsS m lo usp -> AddrPS.img_hi <= lo -> lo <= usp ->
    evt psegsS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegsS)).
  Proof. intros until t6. intros ->. apply (ckc_crc32_combine_op CK). Qed.

  Variables (SP lo pin n : Z) (staged : list byte) (cut : Z).
  Hypothesis LEN : Z.of_nat (length staged) = n.
  Hypothesis LO : AddrPS.img_hi <= lo.
  Hypothesis LOSP : lo + 128 <= SP.
  Hypothesis SPHI : SP + 336 <= 2^64.
  Hypothesis PIN1 : 1 <= pin.
  Hypothesis PINB : pin + 8192 <= lo.         
  Hypothesis NB : n <= 8192.
  Hypothesis CUT : 0 <= cut <= n.

  #[local] Notation vA := (vA26_a staged).
  #[local] Notation vC := (vA26_c pin staged).
  #[local] Notation vA1 := (vA26_a1 staged cut).
  #[local] Notation vA2 := (vA26_a2 staged cut).
  #[local] Notation vC1 := (vA26_c1 pin staged cut).
  #[local] Notation vC2 := (vA26_c2 pin staged cut).
  #[local] Notation vAC := (vA26_ac n staged cut).

  Hypothesis VR : 0 <= vA < 2^32 /\ 0 <= vC < 2^32 /\ 0 <= vA1 < 2^32 /\ 0 <= vA2 < 2^32
                  /\ 0 <= vC1 < 2^32 /\ 0 <= vC2 < 2^32 /\ 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0.

  

  Lemma calls26S : forall (Q : machine_state -> Prop) (m : word -> option byte) (w40 w48 w56 : word)
      (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsS m lo SP -> mem_inv psegsS m ->
    rw_cells psegsS m (SP + 40) [C8 w40] -> rw_cells psegsS m (SP + 48) [C8 w48] -> rw_cells psegsS m (SP + 56) [C8 w56] ->
    rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] ->
    bytes_at psegsS m pin staged ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (vcc vgen vcg : Z),
       vcc = crc32_combine vC1 vC2 (n - cut) -> vgen = crc32_combine_gen (n - cut) -> vcg = crc32_combine_op vC1 vC2 vgen ->
       stk psegsS m' lo SP -> mem_inv psegsS m' -> munch [(lo, SP); (SP + 40, SP + 64)] m m' -> wmono psegsS m m' ->
       rw_cells psegsS m' (SP + 40) [C8 (Z_to_bv 64 vA2)] -> rw_cells psegsS m' (SP + 48) [C8 (Z_to_bv 64 vA1)] ->
       rw_cells psegsS m' (SP + 56) [C8 (Z_to_bv 64 vC)] ->
       rw_cells psegsS m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] -> bytes_at psegsS m' pin staged ->
       evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C20) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 (Z_to_bv 64 n) (Z_to_bv 64 vcg)
                        y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) (Z_to_bv 64 vAC) (Z_to_bv 64 vcc)
                        (Z_to_bv 64 vC) (Z_to_bv 64 vA) (Z_to_bv 64 vA) (Z_to_bv 64 vC1) (Z_to_bv 64 vC2) (Z_to_bv 64 vgen)
                        y28 y29 y30 y31)
             F (Z_to_bv 64 S26_RET_C20) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 0) (Z_to_bv 64 0)
                     (Z_to_bv 64 0) x13 x14 x15 x16 x17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27
                     x28 x29 x30 x31)
          F (Z_to_bv 64 S26_ADLER) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros ST MI W40 W48 W56 SC BY K.
    destruct VR as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz).
    pose proof (munch_refl [(lo, SP); (SP + 40, SP + 64)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (SPLO : AddrPS.img_hi <= SP) by lia.
     
    assert (PSL : PDSL_STATICS + 16 <= AddrPS.img_hi) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
     
    assert (BYS : forall mx, bytes_at psegsS mx pin staged ->
              bytes_at psegsS mx pin (firstn (Z.to_nat cut) staged) /\ bytes_at psegsS mx (pin + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
     
    call (ckc_adler32_null CK F fc (Z_to_bv 64 S26_RET_C1) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c1 _ n pin 1); [lia | lia | exact MI | exact SC |].
    call (ckc_adler32 CK F fc (Z_to_bv 64 S26_RET_C2) SP 1 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c2 _ (vA26_a staged)).
    call (ckc_adler32_z_null CK F fc (Z_to_bv 64 S26_RET_C3) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c3 _ n pin 1); [lia | exact MI | exact SC |].
    call (ckc_adler32_z CK F fc (Z_to_bv 64 S26_RET_C4) SP 1 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c4 _ (vA26_a staged)).
    call (ckc_crc32_null CK F fc (Z_to_bv 64 S26_RET_C5) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c5 _ n pin 0); [lia | exact MI | exact SC |].
    call (ckc_crc32 CK F fc (Z_to_bv 64 S26_RET_C6) SP 0 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c6 _ (vA26_c pin staged)).
    call (ckc_crc32_z_null CK F fc (Z_to_bv 64 S26_RET_C7) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c7 _ n pin 0); [lia | exact MI | exact SC |].
    call (ckc_crc32_z CK F fc (Z_to_bv 64 S26_RET_C8) SP 0 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c8 _ SP (vA26_c pin staged) w56); [exact SPLO | exact SPHI | exact MI | exact W56 |].
    spill26 MI. rename RS into W56.
    call (ckc_adler32_null CK F fc (Z_to_bv 64 S26_RET_C9) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c9 _ cut pin 1); [lia | exact MI | exact SC |].
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_adler32 CK F fc (Z_to_bv 64 S26_RET_C10) SP 1 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb.
     
    eapply (c26_c10 _ SP (vA26_a1 staged cut) w48); [exact SPLO | exact SPHI | exact MI | exact W48 |].
    spill26 MI. rename RS into W48.
    call (ckc_adler32_null CK F fc (Z_to_bv 64 S26_RET_C11) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c11 _ n cut pin 1); [lia | lia | lia | lia | exact MI | exact SC |].
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_adler32 CK F fc (Z_to_bv 64 S26_RET_C12) SP 1 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb.
     
    eapply (c26_c12 _ SP (vA26_a2 staged cut) w40); [exact SPLO | exact SPHI | exact MI | exact W40 |].
    spill26 MI. rename RS into W40.
    call (ckc_crc32_null CK F fc (Z_to_bv 64 S26_RET_C13) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c13 _ cut pin 0); [lia | exact MI | exact SC |].
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_crc32 CK F fc (Z_to_bv 64 S26_RET_C14) SP 0 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb.
     
    eapply (c26_c14 _ (vA26_c1 pin staged cut)).
    call (ckc_crc32_null CK F fc (Z_to_bv 64 S26_RET_C15) SP lo); [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    eapply (c26_c15 _ cut pin 0); [lia | lia | lia | exact MI | exact SC |].
    destruct (BYS _ BY) as (BYa & BYb).
    call (ckc_crc32 CK F fc (Z_to_bv 64 S26_RET_C16) SP 0 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. clear BYa BYb.
     
    eapply (c26_c16 _ (vA26_c2 pin staged cut)).
    call (ckc_adler32_combine CK F fc (Z_to_bv 64 S26_RET_C17) SP (vA26_a1 staged cut) (vA26_a2 staged cut) (n - cut) lo);
      [lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    eapply (c26_c17 _ (adler32_combine_model (vA26_a1 staged cut) (vA26_a2 staged cut) (n - cut))).
    assert (exists v, v = crc32_combine (vA26_c1 pin staged cut) (vA26_c2 pin staged cut) (n - cut)) as [vcc Ecc] by (eexists; reflexivity).
    call (crc32_combine_evtRS vcc (Z_to_bv 64 S26_RET_C18) SP (vA26_c1 pin staged cut) (vA26_c2 pin staged cut) (n - cut) lo);
      [exact Ecc | lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    eapply (c26_c18 _ vcc).
    assert (exists v, v = crc32_combine_gen (n - cut)) as [vgen Egen] by (eexists; reflexivity).
    assert (RG : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen; split; [exact Rg| exact Gnz]).
    call (crc32_combine_gen_evtRS vgen (Z_to_bv 64 S26_RET_C19) SP (n - cut) lo);
      [exact Egen | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    eapply (c26_c19 _ vgen).
    assert (exists v, v = crc32_combine_op (vA26_c1 pin staged cut) (vA26_c2 pin staged cut) vgen) as [vcg Ecg] by (eexists; reflexivity).
    call (crc32_combine_op_evtRS vcg (Z_to_bv 64 S26_RET_C20) SP (vA26_c1 pin staged cut) (vA26_c2 pin staged cut) vgen lo);
      [exact Ecg | lia | lia | lia | exact (proj2 RG) | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    eapply K; [exact Ecc| exact Egen| exact Ecg| exact ST| exact MI| exact MU| exact WM| exact W40| exact W48| exact W56| exact SC| exact BY].
  Qed.
End Calls26S.

Section Arm26S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis STAGE : stage_siteS_stmt librep hp.
  Hypothesis CK : ck_callDP_r2.
  Hypothesis NOTE : note_siteGS_stmt.
   
  Hypothesis Z26S : zstepS 26%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_checksum ps_so set_so_ps.
  Hypothesis BK26S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 26%N.
  Hypothesis BKK26S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 26%N.

   
  Lemma S_A26_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N ->
    S_A26.S_A26_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    intros CORE. unfold S_A26.S_A26_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N
             CORE BK26S BKK26S).
  Qed.

   
  Lemma opnd_pre_of_u8_26 : forall vA v payload, u8_pre vA v payload -> opnd_pre vA v payload.
  Proof.
    intros vA v payload (W & _ & P0 & VB & L & LE & FE & PP & SEP).
    unfold opnd_pre. refine (conj W (conj _ (conj VB (conj L (conj LE (conj FE (conj _ SEP))))))); lia.
  Qed.

   
  Lemma presS_mono26 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
  Proof.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

   
  Lemma presS_munch26 : forall F (W : Z -> Prop) (WS : list (Z * Z)) m m',
    munch WS m m' -> wmono psegsS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientS F W a -> outside WS a) ->
    presS F W m m'.
  Proof.
    intros F W WS m m' MU WM HO a Ha HC.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. apply HO; assumption.
  Qed.

  Theorem cksum26_S : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (proj1 (rw_cells_app psegsS _ _ [_] _) SCC)) as SC0.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 26%N d) with (zstepS 26%N d).
    rewrite Z26S.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_checksum ps_so set_so_ps) with (ZArmsD.opD_checksum (ptr:=bptr) ps_so set_so_ps).
    rewrite (opD_checksum_split ps_so set_so_ps).
    rewrite <- S26_ENTRY_arm. unfold wz in *.
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. rewrite T1. cbn [negb].
     
    apply PA_fr_lib.implM_prefix'.
    eapply (c26_s0 _ (A1 + 16) m FR fc); [clear - B1 B4 AH; lia| exact MEMI| exact SC0| |].
    { intros D0. exfalso. clear - B1 D0. lia. }
    intros _. apply evt_done.
     
    eapply implMD_bind.
    { assert (SDP : STAGE_DEPTHP <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (STAGE F d st m c SPD (A1 + 16) 0%nat K_RAW FR fc).
       
      -   exact AOK.
      -   exact MI.
      -   exact DI.
      -   lia.
      -   replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia. exact SC0.
      -   clear - B1 B4 AH. lia.
      -   left. reflexivity.
      -   unfold ARM_STACK_S in *. subst SPD. unfold S_DS_FRAME in *. lia.
      -   subst SPD. lia.
      -   subst SPD. unfold S_DS_FRAME. clear - A16. Z.div_mod_to_equations. lia. }
    cbv beta. intros inb d2 st2 ms2 PO2. unfold stageP_post in PO2. cbv beta iota in PO2.
    destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & c2 & -> & -> & MC2 & EH2 & EA2
                     & K12 & MF12 & DI2 & ILEN & IBY & INB2 & MU2 & WM2 & PR12).
    rewrite (ret_pc_even S26_RET_STAGE) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU2.
    pose proof K12 as (J2P & J2C & J2F & J2H & J2T & J2A & J2B & J2S & J2N & J2OB & J2OW & J2DG & J2TE).
     
    assert (LOC2 : rw_cells psegsS m2 SPD [CB 232 loc]).
    { eapply rw_cells_transport; [exact LOC| exact MU2| exact WM2|]. cbn. unfold S_V_OFF, S_DS_FRAME in *. subst SPD.
      clear - B1 B4 AH AL ALO ALS. unfold ARM_STACK_S in *. lia. }
    assert (SVC2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC| exact MU2| exact WM2|]. rewrite cs_mapC8_26, LSV. cbn.
      unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *. subst SPD. clear - B1 B4 AH AL ALO ALS. unfold ARM_STACK_S in *. lia. }
     
    pose proof (rw_cells_split_CB psegsS m2 SPD [] 232 loc [] [40; 8; 8; 8; 168]%nat LOC2 ltac:(reflexivity)) as LS2.
    cbn [mk_CB_cells app] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (CB 40 ?b0 :: CB 8 ?b1 :: CB 8 ?b2 :: CB 8 ?b3 :: CB 168 ?b4 :: _) =>
      set (l0 := b0) in LS2; set (j40 := b1) in LS2; set (j48 := b2) in LS2; set (j56 := b3) in LS2; set (l4 := b4) in LS2 end.
    pose proof (rw_cells_cb_wordsS m2 SPD [CB 40 l0] 1 j40 [CB 8 j48; CB 8 j56; CB 168 l4] LS2) as LS2a. clear LS2.
    cbn [zcells zjunks app map firstn skipn] in LS2a.
    pose proof (rw_cells_cb_wordsS m2 SPD [CB 40 l0; C8 (Z_to_bv 64 (zjunk (firstn 8 j40)))] 1 j48 [CB 8 j56; CB 168 l4] LS2a) as LS2b.
    clear LS2a. cbn [zcells zjunks app map firstn skipn] in LS2b.
    pose proof (rw_cells_cb_wordsS m2 SPD [CB 40 l0; C8 (Z_to_bv 64 (zjunk (firstn 8 j40))); C8 (Z_to_bv 64 (zjunk (firstn 8 j48)))] 1 j56
                  [CB 168 l4] LS2b) as LS2c.
    clear LS2b. cbn [zcells zjunks app map firstn skipn] in LS2c.
    set (w40 := Z_to_bv 64 (zjunk (firstn 8 j40))) in LS2c.
    set (w48 := Z_to_bv 64 (zjunk (firstn 8 j48))) in LS2c.
    set (w56 := Z_to_bv 64 (zjunk (firstn 8 j56))) in LS2c.
     
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2c) as [FL0 LS2d]. cbn [cells_size csize Nat.add] in LS2d. clear LS2c.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2d) as [W40 LS2e]. cbn [cells_size csize Nat.add] in LS2e. clear LS2d.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2e) as [W48 LS2f]. cbn [cells_size csize Nat.add] in LS2f. clear LS2e.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2f) as [W56 FHI]. cbn [cells_size csize Nat.add] in FHI. clear LS2f.
    replace (SPD + Z.of_nat 40) with (SPD + 40) in W40 by lia.
    replace (SPD + Z.of_nat 40 + Z.of_nat 8) with (SPD + 48) in W48 by lia.
    replace (SPD + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8) with (SPD + 56) in W56 by lia.
    replace (SPD + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (SPD + 64) in FHI by lia.
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    pose proof (u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
     
    eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz (lengthN inb)) (A26D.boundedD (lengthN inb))); [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) (lengthN inb) d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    destruct (A26D.boundedD (lengthN inb) d2) as [ct d3] eqn:EBD.
    cbn [fst snd] in BB, REL3, WF3, K23 |- *.
    set (P := to_bytes (d_prog d2)) in *.
    assert (ENZ : Z.of_N (lengthN inb) = zlength inb) by (unfold zlength; rewrite lengthN_length; lia).
    rewrite ENZ in BB |- *.
    set (n := zlength inb) in *.
    set (cut := Z.of_N ct) in *.
    assert (N0 : 0 <= n) by (subst n; unfold zlength; lia).
    assert (NB : n <= 8192) by exact ILEN.
    assert (CUTE : cut = u16_val c2 P mod (n + 1)).
    { rewrite BB. unfold bounded_val, cap_clamp, DSL_BUF_MAX.
      replace (65536 <? n) with false by (symmetry; apply Z.ltb_ge; clear - NB; lia). reflexivity. }
    assert (CUTR : 0 <= cut <= n).
    { rewrite CUTE. pose proof (Z.mod_pos_bound (u16_val c2 P) (n + 1) ltac:(clear - N0; lia)) as X. clear - X. lia. }
     
    assert (SC2 : rw_cells psegsS m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC0| exact MU2| exact WM2|]. cbn. unfold S_V_OFF, PDSL_STATICS in *.
      let t := eval vm_compute in AddrPS.d_dsl_alloc_armed in
      assert (PSL : t + 24 <= AddrPS.img_hi) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
      unfold STAGE_DEPTHP in *.
      clear - B1 B2 B3 B4 B5 AH AL ALO ALS PSL. unfold ARM_STACK_S, S_DS_FRAME in *. subst SPD. lia. }
    assert (STD2 : stk psegsS m2 (ac_lo F) SPD).
    { destruct (stk_split psegsS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; subst SPD; lia)) as [SL _].
      exact SL. }
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (pose proof REL2 as (E21 & _); rewrite E21; unfold u8ro; exact PAY2).
    unfold wz in *.
    

    assert (EVO : S_V_OFF = 480) by reflexivity.
    assert (EDF : S_DS_FRAME = 336) by reflexivity.
    assert (PSLA : PDSL_STATICS + 16 <= 140735332483072) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
    assert (PSLB : AddrPS.d_dsl_alloc_armed + 24 <= 140735332483072) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
    assert (LENb : Z.of_nat (length (to_bytes inb)) = n) by (subst n; unfold zlength; rewrite PA_fr_lib.to_bytes_length; reflexivity).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (c26_s1 _ n m2 FR fc).
     
    eapply evt_cut; [eapply (P_dsl_u16_spec (ac_sp F + S_V_OFF) c2 P); [exact V2| exact PB2| exact MEMI2| apply opnd_pre_of_u8_26; exact PRE2]|].
    intros ms3 (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S26_RET_U16) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
    assert (SC3 : rw_cells psegsS m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU3| exact WM3|]. cbn.
      clear - EVO EDF PSLA PSLB AL ALO ALS ESPD. unfold ARM_STACK_S in *. subst SPD. lia. }
    assert (W403 : rw_cells psegsS m3 (SPD + 40) [C8 w40]).
    { eapply rw_cells_transport; [exact W40| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (W483 : rw_cells psegsS m3 (SPD + 48) [C8 w48]).
    { eapply rw_cells_transport; [exact W48| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (W563 : rw_cells psegsS m3 (SPD + 56) [C8 w56]).
    { eapply rw_cells_transport; [exact W56| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (FL03 : rw_cells psegsS m3 SPD [CB 40 l0]).
    { eapply rw_cells_transport; [exact FL0| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (FHI3 : rw_cells psegsS m3 (SPD + 64) [CB 168 l4]).
    { eapply rw_cells_transport; [exact FHI| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (SVC3 : rw_cells psegsS m3 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC2| exact MU3| exact WM3|]. rewrite cs_mapC8_26, LSV. cbn. unfold S_DS_SAVES_OFF.
      clear - EVO EDF AL ALO ALS ESPD. subst SPD. lia. }
    assert (BY3 : bytes_at psegsS m3 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB2| exact MU3|]. cbn [disjoint_from]. rewrite LENb.
      clear - EVO EDF AL ALO ALS ESPD B4 NB N0 AH. unfold ARM_STACK_S in *. subst SPD. lia. }
    assert (STD3 : stk psegsS m3 (ac_lo F) SPD).
    { eapply stk_transport_disjoint; [exact STD2| exact MU3| exact WM3|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    clear SC2 W40 W48 W56 FL0 FHI SVC2 INB2 STD2.
     
    pose proof PRE2 as (PW & _ & _ & _ & _ & PLE & _ & _ & _).
    pose proof (u16_bounds (mv_frame_end c2) P (mv_pc c2) PLE) as [UB _].
    eapply (c26_s2 _ n (fst (u16_fun (mv_frame_end c2) P (mv_pc c2)))); [clear - N0 NB; lia| exact UB|].
    replace (fst (u16_fun (mv_frame_end c2) P (mv_pc c2)) mod (n + 1)) with cut
      by (rewrite CUTE; reflexivity).
     
    set (staged := to_bytes inb) in *.
    assert (LENn : Z.of_nat (length staged) = n) by (subst staged n; unfold zlength; rewrite PA_fr_lib.to_bytes_length; reflexivity).
    pose proof (vA26_ranges (A1 + 16) n staged cut NB CUTR) as VR.
    eapply (calls26S FR fc CK SPD (ac_lo F) (A1 + 16) n staged cut).
    all: try first [ exact LENn | exact VR | exact CUTR | exact NB
                   | (clear - ALO ALS AL; unfold ARM_STACK_S, S_DS_FRAME in *; subst SPD; lia)
                   | (clear - B1 B4 AH AL ALO; lia)
                   | (unfold S_DS_FRAME, S_TR_FRAME in *; subst SPD; clear - AAB AB47; lia) ].
    all: try eassumption.
     
    intros m4 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 vcc vgen vcg Ecc Egen Ecg ST4 MI4 MU4 WM4 W404 W484 W564 SC4 BY4.
     
    assert (INBM : map bv_unsigned staged = inb) by (subst staged; apply to_bytes_unsigned; exact IBY).
    assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut inb)) by (unfold zfirstn; apply bytes_ok_firstn; exact IBY).
    assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut inb)) by (unfold zskipn; apply ByteFacts.bytes_ok_skipn; exact IBY).
    assert (EF1 : map bv_unsigned (firstn (Z.to_nat cut) staged) = zfirstn cut inb) by (unfold zfirstn; rewrite <- firstn_map, INBM; reflexivity).
    assert (EF2 : map bv_unsigned (skipn (Z.to_nat cut) staged) = zskipn cut inb) by (unfold zskipn; rewrite <- skipn_map, INBM; reflexivity).
    assert (EQa : vA26_a staged = adler32_m (adler32_m 0 None) (Some inb))
      by (unfold vA26_a; rewrite INBM; apply adler26_agree; exact IBY).
    assert (EQc : vA26_c (A1 + 16) staged = crc32_m (crc32_m 0 None) (Some inb))
      by (unfold vA26_c; rewrite INBM; apply crc26_agree; exact IBY).
    assert (EQa1 : vA26_a1 staged cut = adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
      by (unfold vA26_a1; rewrite EF1; apply adler26_agree; exact FB1).
    assert (EQa2 : vA26_a2 staged cut = adler32_m (adler32_m 0 None) (Some (zskipn cut inb)))
      by (unfold vA26_a2; rewrite EF2; apply adler26_agree; exact FB2).
    assert (EQc1 : vA26_c1 (A1 + 16) staged cut = crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
      by (unfold vA26_c1; rewrite EF1; apply crc26_agree; exact FB1).
    assert (EQc2 : vA26_c2 (A1 + 16) staged cut = crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
      by (unfold vA26_c2; rewrite EF2; apply crc26_agree; exact FB2).
    assert (EQac : vA26_ac n staged cut
                   = adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut)).
    { unfold vA26_ac. rewrite adler32_combine_agree, EQa1, EQa2. reflexivity. }
    pose proof VR as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz).
    assert (Rac : 0 <= vA26_ac n staged cut < 2^32).
    { unfold vA26_ac. apply adler32_combine_model_range; unfold vA26_a1, vA26_a2;
        (apply adler32_z_model_ok; [exact adler_ok_1| apply bytes_map_unsigned]). }
     
    assert (Evgen : vgen = crc32_combine_gen_m (n - cut)) by (rewrite Egen; apply crc32_combine_gen_agree).
    assert (Evcc : vcc = crc32_combine_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) (crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) (n - cut))
      by (rewrite Ecc, <- EQc1, <- EQc2; apply crc32_combine_agree; exact Rc1).
    assert (Evcg : vcg = crc32_combine_op_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) (crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
                           (crc32_combine_gen_m (n - cut)))
      by (rewrite Ecg, <- EQc1, <- EQc2, <- Evgen; apply crc32_combine_op_agree; [exact Rc1| rewrite Egen; clear - Rg Gnz; lia]).
     
    rewrite EQac, EQa, EQc, EQc1, EQc2, Evcc, Evgen, Evcg.
    rewrite EQa2 in W404. rewrite EQa1 in W484. rewrite EQc in W564.
    rewrite EQa in Ra. rewrite EQc in Rc. rewrite EQa1 in Ra1. rewrite EQa2 in Ra2. rewrite EQc1 in Rc1. rewrite EQc2 in Rc2.
    rewrite EQac in Rac.
    set (am := adler32_m (adler32_m 0 None) (Some inb)) in *.
    set (cm := crc32_m (crc32_m 0 None) (Some inb)) in *.
    set (a1m := adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (a2m := adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) in *.
    set (c1m := crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (c2m := crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) in *.
    set (acm := adler32_combine_m a1m a2m (n - cut)) in *.
    set (genm := crc32_combine_gen_m (n - cut)) in *.
    set (ccm := crc32_combine_m c1m c2m (n - cut)) in *.
    set (cgm := crc32_combine_op_m c1m c2m genm) in *.
     
    assert (Rcc : 0 <= ccm < 2^32).
    { rewrite <- Evcc, Ecc. unfold crc32_combine, crc32_combine64, crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rcg : 0 <= cgm < 2^32).
    { rewrite <- Evcg, Ecg. unfold crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rgen : 0 <= genm < 2^32) by (rewrite <- Evgen, Egen; exact Rg).
     
    eapply (c26_c20 _ SPD n cut am am cm cm acm ccm cgm m4 FR fc);
      [ unfold S_DS_FRAME, ARM_STACK_S in *; subst SPD; clear - ALO ALS AL; lia
      | unfold S_DS_FRAME, S_TR_FRAME in *; subst SPD; clear - AAB AB47; lia
      | exact MI4 | exact W564 | lia | lia | lia | lia | lia | lia | lia |].
     
    assert (FL04 : rw_cells psegsS m4 SPD [CB 40 l0]).
    { eapply rw_cells_transport; [exact FL03| exact MU4| exact WM4|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (FHI4 : rw_cells psegsS m4 (SPD + 64) [CB 168 l4]).
    { eapply rw_cells_transport; [exact FHI3| exact MU4| exact WM4|]. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
    assert (SVC4 : rw_cells psegsS m4 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC3| exact MU4| exact WM4|]. rewrite cs_mapC8_26, LSV. cbn. unfold S_DS_SAVES_OFF.
      clear - EVO EDF ESPD. subst SPD. lia. }
    set (c3 := set_pc c2 (snd (u16_fun (mv_frame_end c2) P (mv_pc c2)))) in *.
    assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size. cbn.
      clear - EVO EDF ESPD. subst SPD. lia. }
    set (W24 := [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_lo F, SPD); (SPD + 40, SPD + 64)]).
    assert (MU24 : munch W24 m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU4]];
        unfold sub_fp, W24; cbn [outside]; intros; lia. }
    assert (WM24 : wmono psegsS m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (WB24 : PA_fr_lib.wbelow W24 (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold W24. repeat constructor; cbn; clear - EVO EDF ESPD ALS; unfold ARM_STACK_S in *; subst SPD; lia. }
    assert (STF4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(clear - EVO EDF ESPD ALS; unfold ARM_STACK_S in *; subst SPD; lia))
        as [_ SR2].
      destruct (stk_split psegsS m2 SPD (SPD + 40) (ac_sp F) SR2 ltac:(clear - EDF ESPD; subst SPD; lia)) as [SA SR3].
      destruct (stk_split psegsS m2 (SPD + 40) (SPD + 64) (ac_sp F) SR3 ltac:(clear - EDF ESPD; subst SPD; lia)) as [_ SCt].
      assert (SA4 : stk psegsS m4 SPD (SPD + 40)).
      { eapply stk_transport_disjoint; [exact SA| exact MU24| exact WM24|]. unfold W24. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
      assert (SC4t : stk psegsS m4 (SPD + 64) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SCt| exact MU24| exact WM24|]. unfold W24. cbn. clear - EVO EDF ESPD. subst SPD. lia. }
      assert (SB40 : stk psegsS m4 (SPD + 40) (SPD + 48)).
      { pose proof (stk_of_rw_cells psegsS m4 _ _ W404) as X. cbn [cells_size csize] in X. replace (SPD + 40 + Z.of_nat 8) with (SPD + 48) in X by lia. exact X. }
      assert (SB48 : stk psegsS m4 (SPD + 48) (SPD + 56)).
      { pose proof (stk_of_rw_cells psegsS m4 _ _ W484) as X. cbn [cells_size csize] in X. replace (SPD + 48 + Z.of_nat 8) with (SPD + 56) in X by lia. exact X. }
      assert (SB56 : stk psegsS m4 (SPD + 56) (SPD + 64)).
      { pose proof (stk_of_rw_cells psegsS m4 _ _ W564) as X. cbn [cells_size csize] in X. replace (SPD + 56 + Z.of_nat 8) with (SPD + 64) in X by lia. exact X. }
      eapply (stk_merge psegsS m4 _ SPD); [exact ST4| |clear - EVO EDF ESPD ALS; unfold ARM_STACK_S in *; subst SPD; lia].
      eapply (stk_merge psegsS m4 _ (SPD + 40)); [exact SA4| |clear - EDF ESPD; subst SPD; lia].
      eapply (stk_merge psegsS m4 _ (SPD + 48)); [exact SB40| |clear - EDF ESPD; subst SPD; lia].
      eapply (stk_merge psegsS m4 _ (SPD + 56)); [exact SB48| |clear - EDF ESPD; subst SPD; lia].
      eapply (stk_merge psegsS m4 _ (SPD + 64)); [exact SB56| exact SC4t| clear - EDF ESPD; subst SPD; lia]. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
     
    assert (DST3 : d_steps d3 = d_steps d2).
    { pose proof (boundedD_prstep (lengthN inb) d2) as PS3'. rewrite EBD in PS3'. cbn [snd] in PS3'.
      exact (af_steps _ _ (mf_arm_frame 0 d2 d3 (prstep_mf _ _ PS3' (mf_pcfe _ _ _ MF12))
               ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))). }
    assert (MC4 : MemInvSc librep hp F d3 st m4 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m4 W24 c2 c3);
        first [ exact AOK | exact MC2 | exact MU24 | exact WM24 | exact WB24 | exact MI4 | exact STF4 | exact V4 | exact REL3
              | exact WF3 | reflexivity | exact E3A | exact E3H | exact E3T | exact E3B | exact E3P | exact E3C | exact E3S | exact E3N
              | exact DST3 | (rewrite DST3; apply Z.le_refl) ]. }
     
    pose proof (boundedD_prstep (lengthN inb) d2) as PS3. rewrite EBD in PS3. cbn [snd] in PS3.
    pose proof (mf_pcfe _ _ _ MF12) as PC2.
    pose proof (prstep_mf _ _ PS3 PC2) as MF23. pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (MF03 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF12| exact MF23| lia| lia]. }
    pose proof (mf_pcfe _ _ _ MF03) as PC3.
    assert (OB3 : d_out_bytes d3 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF03) as Xa; clear - Xa RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia).
     
    set (frame := [CB 40 l0; C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); CB 168 l4] ++ map C8 sv).
    assert (FRM4 : rw_cells psegsS m4 SPD frame).
    { subst frame. apply (proj2 (rw_cells_app psegsS _ _ [_; _; _; _; _] _)). split.
      - apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact FL04|]. cbn [cells_size csize]. change (Z.of_nat 40) with 40.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact W404|]. cbn [cells_size csize]. change (Z.of_nat 8) with 8.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [replace (SPD + 40 + 8) with (SPD + 48) by lia; exact W484|].
        cbn [cells_size csize]. change (Z.of_nat 8) with 8.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [replace (SPD + 40 + 8 + 8) with (SPD + 56) by lia; exact W564|].
        cbn [cells_size csize]. change (Z.of_nat 8) with 8. replace (SPD + 40 + 8 + 8 + 8) with (SPD + 64) by lia. exact FHI4.
      - cbn [cells_size csize Nat.add]. change (Z.of_nat 232) with S_DS_SAVES_OFF. exact SVC4. }
    assert (FRS : Z.of_nat (cells_size frame) = 336).
    { subst frame. rewrite cells_size_app, cs_mapC8_26, LSV. cbn [cells_size csize Nat.add Nat.mul]. reflexivity. }
     
    unfold tail26. cbv zeta.
    assert (Rn64 : 0 <= n < 2^64) by (clear - N0 NB; lia).
    assert (Rcut64 : 0 <= cut < 2^64) by (clear - CUTR NB; lia).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d3 st m4 c3 ZF_checksum_n _
                [PA_lu n; PA_lu cut; PA_lu am; PA_lu cm;
                 PA_i (if ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool then 1 else 0)]
                S26_FMT1 [] frame).
      -   exact AOK.
      -   exact MC4.
      -   exact FRM4.
      -   rewrite FRS. clear - EDF ESPD. subst SPD. lia.
      -   clear - A16 EDF ESPD. subst SPD. Z.div_mod_to_equations. lia.
      -   lia.
      -   unfold S_VNOTE_DEPTH, ARM_STACK_S in *. clear - ALS EDF ESPD. subst SPD. lia.
      -   cbn [u64s map app]. apply bytes_at_nil.
        clear - EDF ESPD AAB AB47 ALS ALO AL. unfold S_TR_FRAME, ARM_STACK_S in *. subst SPD. lia.
      -   vm_compute. reflexivity.
      -   cbn [args_static_S Pf_iface.args_static Pf_iface.arg_static app].
        split; [lu26 Rn64|]. split; [lu26 Rcut64|]. split; [lu26 Ra|]. split; [lu26 Rc|].
        destruct ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool;
          cbn; repeat split; first [lia | reflexivity | exact I | (vm_compute; reflexivity)].
      -  
        apply zline_checksum; [exact Rn64| exact Rcut64| exact Ra| exact Rc|].
        destruct ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool; cbn; lia.
      -   vm_compute. reflexivity.
      -   apply l26_1_len.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO EDF ESPD. subst SPD. lia.
      -   exact OB3.
      -   exact FC. }
    cbv beta. intros [] d5' st5 ms5 PO5.
    destruct PO5 as (o0 & o1 & o2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FC5 & Ed5 & MC5
                     & FRc5 & PR5 & MU5 & WM5).
    cbn [snd] in Ed5. subst d5'.
    set (l1 := s"checksum n=" ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply l26_1_len).
    assert (DI5 : dinv (PA_model.vnote_d true l1 d3)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB3| exact DI3]).
    assert (MF05 : mf 1 d (PA_model.vnote_d true l1 d3)).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF03| apply vnote_d_mf; [clear - LL1; lia| exact PC3]| lia| lia]. }
    set (d5 := PA_model.vnote_d true l1 d3) in *.
    match type of MC5 with MemInvSc _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    rewrite (ret_pc_even S26_RET_N1) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
    assert (OB5 : d_out_bytes d5 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF05) as Xa; clear - Xa RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia).
    pose proof (mf_pcfe _ _ _ MF05) as PC5.
    pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & C6B5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                       & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZ5).
     
    pose proof (proj1 (proj1 (rw_cells_app psegsS _ _ [_; _; _; _; _] _) FRc5)) as F5a.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) F5a) as [_ F5b]. cbn [cells_size csize Nat.add] in F5b.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) F5b) as [W405 F5c]. cbn [cells_size csize Nat.add] in F5c.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) F5c) as [W485 _].
    replace (SPD + Z.of_nat 40) with (SPD + 40) in W405 by lia.
    replace (SPD + Z.of_nat 40 + Z.of_nat 8) with (SPD + 48) in W485 by lia.
    clear F5a F5b F5c.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (c26_n2 _ SPD (Z_to_bv 64 a1m) (Z_to_bv 64 a2m) m5 FR5 fc5);
      [ unfold S_DS_FRAME, ARM_STACK_S in *; subst SPD; clear - ALO ALS AL; lia
      | unfold S_DS_FRAME, S_TR_FRAME in *; subst SPD; clear - AAB AB47; lia
      | exact MEMI5 | exact W485 | exact W405 |].
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d5 st5 m5 c5 ZF_adler_z _
                [PA_lu am; PA_lu a1m; PA_lu a2m; PA_lu acm] S26_FMT2 [] frame).
      -   exact AOK.
      -   exact MC5.
      -   exact FRc5.
      -   rewrite FRS. clear - EDF ESPD. subst SPD. lia.
      -   clear - A16 EDF ESPD. subst SPD. Z.div_mod_to_equations. lia.
      -   lia.
      -   unfold S_VNOTE_DEPTH, ARM_STACK_S in *. clear - ALS EDF ESPD. subst SPD. lia.
      -   cbn [u64s map app]. apply bytes_at_nil.
        clear - EDF ESPD AAB AB47 ALS ALO AL. unfold S_TR_FRAME, ARM_STACK_S in *. subst SPD. lia.
      -   vm_compute. reflexivity.
      -   cbn [args_static_S Pf_iface.args_static Pf_iface.arg_static app].
        split; [lu26 Ra|]. split; [lu26 Ra1|]. split; [lu26 Ra2|]. split; [lu26 Rac| try exact I].
      -   apply zline_adler_z; assumption.
      -   vm_compute. reflexivity.
      -   apply l26_2_len.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO EDF ESPD. subst SPD. lia.
      -   exact OB5.
      -   exact FC5. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0' & o1' & o2' & r0' & r1' & r2' & r3' & r4' & r5' & r6' & r7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FC6
                     & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'.
    set (l2 := s"  adler_z=" ++ _) in *.
    assert (LL2 : 1 <= zlength l2 <= 239) by (subst l2; apply l26_2_len).
    assert (DI6 : dinv (PA_model.vnote_d true l2 d5)) by (apply vnote_d_dinv; [clear - LL2; lia| exact OB5| exact DI5]).
    assert (MF06 : mf 2 d (PA_model.vnote_d true l2 d5)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL2; lia| exact PC5]| lia| lia]. }
    set (d6 := PA_model.vnote_d true l2 d5) in *.
    match type of MC6 with MemInvSc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    rewrite (ret_pc_even S26_RET_N2) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF06) as Xa; clear - Xa RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia).
    pose proof (mf_pcfe _ _ _ MF06) as PC6.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (c26_n3 _ m6 FR6 fc6).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d6 st6 m6 c6 ZF_crc_z _
                [PA_lu cm; PA_lu c1m; PA_lu c2m; PA_lu ccm; PA_lu genm; PA_lu cgm] S26_FMT3 [] frame).
      -   exact AOK.
      -   exact MC6.
      -   exact FRc6.
      -   rewrite FRS. clear - EDF ESPD. subst SPD. lia.
      -   clear - A16 EDF ESPD. subst SPD. Z.div_mod_to_equations. lia.
      -   lia.
      -   unfold S_VNOTE_DEPTH, ARM_STACK_S in *. clear - ALS EDF ESPD. subst SPD. lia.
      -   cbn [u64s map app]. apply bytes_at_nil.
        clear - EDF ESPD AAB AB47 ALS ALO AL. unfold S_TR_FRAME, ARM_STACK_S in *. subst SPD. lia.
      -   vm_compute. reflexivity.
      -   cbn [args_static_S Pf_iface.args_static Pf_iface.arg_static app].
        split; [lu26 Rc|]. split; [lu26 Rc1|]. split; [lu26 Rc2|]. split; [lu26 Rcc|]. split; [lu26 Rgen|]. split; [lu26 Rcg| try exact I].
      -   apply zline_crc_z; try assumption; clear - Rcc Rcg Rgen; lia.
      -   vm_compute. reflexivity.
      -   apply l26_3_len.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO EDF ESPD. subst SPD. lia.
      -   exact OB6.
      -   exact FC6. }
    cbv beta. intros [] d7' st7 ms7 PO7.
    destruct PO7 as (o0'' & o1'' & o2'' & r0'' & r1'' & r2'' & r3'' & r4'' & r5'' & r6'' & r7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7
                     & m7 & -> & FC7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7. subst d7'.
    set (l3 := s"  crc_z=" ++ _) in *.
    assert (LL3 : 1 <= zlength l3 <= 239) by (subst l3; apply l26_3_len).
    assert (DI7 : dinv (PA_model.vnote_d true l3 d6)) by (apply vnote_d_dinv; [clear - LL3; lia| exact OB6| exact DI6]).
    assert (MF07 : mf 3 d (PA_model.vnote_d true l3 d6)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mf; [clear - LL3; lia| exact PC6]| lia| lia]. }
    set (d7 := PA_model.vnote_d true l3 d6) in *.
    match type of MC7 with MemInvSc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
    rewrite (ret_pc_even S26_RET_N3) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (c26_t _ m7 FR7 fc7).
    apply evt_done.
     
    apply implMD_ret. apply evt_done.
     
    assert (PR24 : presS F (winArmS F) m2 m4).
    { eapply (presS_munch26 F (winArmS F) W24 m2 m4); [exact MU24| exact WM24|].
      intros a Ha HC. unfold W24. cbn [outside].
      unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
      - unfold winArmS, winVS, winDS in H2.
        repeat split; try exact I; intros X; apply H2;
          first [ (left; clear - X EVO; lia) | (right; unfold S_DS_SAVES_OFF; clear - X H1 EDF ESPD; subst SPD; lia)
                | (exfalso; clear - X H1 EDF ESPD; subst SPD; lia) ].
      - destruct HC as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
        destruct b as [[pb ab] sb]. cbn in Hr, Q1, Q4.
        repeat split; try exact I; intros X; clear - X Hr Q4 ALO ALS AL EVO EDF ESPD; unfold ARM_STACK_S in *; subst SPD; lia.
      - repeat split; try exact I; intros X; clear - X HC ALO ALS AL EVO EDF ESPD; unfold ARM_STACK_S, PRELRO_LO in *; subst SPD; lia. }
    assert (WIN : forall a, winVS F a -> winArmS F a) by (intros a X; left; exact X).
    assert (PRA : presS F (winArmS F) m m7).
    { eapply PA_fr_lib.presS_trans; [eapply presS_mono26; [exact WIN| exact PR12]|].
      eapply PA_fr_lib.presS_trans; [exact PR24|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono26; [exact WIN| exact PR5]|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono26; [exact WIN| exact PR6]| eapply presS_mono26; [exact WIN| exact PR7]]. }
     
    pose proof (proj1 (rw_cells_app psegsS _ _ [_; _; _; _; _] _) FRc7) as [BAND7 SV7].
    cbn [cells_size csize Nat.add] in SV7. change (Z.of_nat 232) with S_DS_SAVES_OFF in SV7.
    assert (BAND7' : rw_cells psegsS m7 SPD ([] ++ [CB 40 l0; C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); CB 168 l4] ++ []))
      by (cbn [app]; exact BAND7).
    pose proof (rw_cells_merge psegsS m7 _ [] _ [] BAND7') as LB7. cbn [app cells_size csize Nat.add] in LB7.
    assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| vm_compute; discriminate]).
     
    unfold arm_postS. cbv beta iota.
    exists (Z_to_bv 64 S26_RET_N3), o0'', o1'', o2'', (Z_to_bv 64 (ac_sp F + S_V_OFF)), r0'', r1'', r2'', r3'', r4'', r5'', r6'', r7'',
      (Z_to_bv 64 cut), (Z_to_bv 64 cgm), (Z_to_bv 64 acm), (Z_to_bv 64 ccm), (Z_to_bv 64 cm), (Z_to_bv 64 am), (Z_to_bv 64 cm),
      (Z_to_bv 64 c1m), (Z_to_bv 64 c2m), (Z_to_bv 64 genm), o3'', o4'', o5'', o6'', FR7, fc7, m7.
    eexists.
    split; [unfold wz, DSL_OK; reflexivity|].
    split; [exact FC7|].
    split; [unfold DSL_OK; lia|].
    split; [exists c7; exact MC7|].
    split; [exact SV7|].
    split; [exact LB7|].
    split; [exact PRA|].
    exact AF7.
  Qed.

   
  Theorem S_A26_proof : S_A26.S_A26_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM TW STAGE CK NOTE Z26S BK26S BKK26S.
    exact (S_A26_of_core cksum26_S).
  Qed.
End Arm26S.
