(*                        (api r2          UBSAN, pin                     , lps         ): D17b/DU/Tr2/Pf/U_S01_T_proof.v =
   the proof of segment U_S01_T (D17b/DU/Tr2/Seg/U_S01_T.frag_T_stmtP): target_run+0x0 -> target_run+0x1ac (the repeat head).
   Ported from           's r2 plain                         + P_S01_T_proof.v (themselves the 11-15                     +
   P_fr_T.v) with the r2 UBSan code: frame 1312; three constant bands (C @48: 2 words, A @96: 6 words, B @152: 14 words) and
   scratch [SPF, +48), [SPF+64, +96), [SPF+144, +152); line @264, V @504, locals @1152, saves @1208; cfgA in s1, L only in band B
   word 8 (slot 216); the pointer-overflow guards at target_run+0x58, +0x74, +0xa4 (jumps to target_run+0x2c80 not taken);
   the r2 UBSan loop register file at the repeat head. Callee tramp_alloc_extend: the BUILT w2               specs.
   Section hypotheses: none (the 11-15 frag_T proof has none).
        the built D17b/DU/RDriver_iface.PTARGET_RUN_STACK (1200 + 65536) is too small for the r2 frame 1312; the walk is
   proved as [frag_T_proof_lo] with the one extra premise LO_FRAME : lo + P_TR_FRAME + ARM_STACK_P <= bv_unsigned sp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S01_T.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** Part 1: the walk (the UBSan twin of the r2 plain              ) *)
(* ===================================================================== *)

Lemma u_rw_eqa : forall m a b cs, rw_cells psegs m a cs -> a = b -> rw_cells psegs m b cs.
Proof. intros m a b cs H E. subst b. exact H. Qed.

(** the three constant bands while the prologue fills them, word i at band offset 8 i *)
Definition bandC_of (zs : list Z) : list cell := [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0))].
Definition bandA_of (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0))].
Definition bandB_of (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0)); C8 (Z_to_bv 64 (nth 6 zs 0)); C8 (Z_to_bv 64 (nth 7 zs 0));
   C8 (Z_to_bv 64 (nth 8 zs 0)); C8 (Z_to_bv 64 (nth 9 zs 0)); C8 (Z_to_bv 64 (nth 10 zs 0)); C8 (Z_to_bv 64 (nth 11 zs 0));
   C8 (Z_to_bv 64 (nth 12 zs 0)); C8 (Z_to_bv 64 (nth 13 zs 0))].

Lemma bandC_of_zcells : forall zs, length zs = 2%nat -> zcells zs = bandC_of zs.
Proof. intros zs L. do 3 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.
Lemma bandA_of_zcells : forall zs, length zs = 6%nat -> zcells zs = bandA_of zs.
Proof. intros zs L. do 7 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.
Lemma bandB_of_zcells : forall zs, length zs = 14%nat -> zcells zs = bandB_of zs.
Proof. intros zs L. do 15 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.

(** band B after the walk to tramp_alloc_extend: pay @184 = word 4, pay_len @192 = 5, seed @200 = 6, config_len @216 = 8 *)
Definition t0_bandB (zs : list Z) (payA PL seed L : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; payA; PL; seed; nth 7 zs 0; L; nth 9 zs 0; nth 10 zs 0; nth 11 zs 0;
   nth 12 zs 0; nth 13 zs 0].

(** ** The freshly carved 1,312-byte frame re-read in target_run's r2 UBSan layout (D17b/DU/Tr2/PSpFrame header) *)
Lemma frame_recast : forall m A junk, rw_cells psegs m A [CB 1312 junk] ->
  exists (scr sc2 sc3 line vjunk loc : list byte) (zC zA zB svj : list Z),
    rw_cells psegs m A [CB 48 scr] /\ rw_cells psegs m (A + 48) (bandC_of zC) /\ length zC = 2%nat
    /\ rw_cells psegs m (A + 64) [CB 32 sc2] /\ rw_cells psegs m (A + 96) (bandA_of zA) /\ length zA = 6%nat
    /\ rw_cells psegs m (A + 144) [CB 8 sc3] /\ rw_cells psegs m (A + 152) (bandB_of zB) /\ length zB = 14%nat
    /\ rw_cells psegs m (A + 264) [CB 240 line] /\ rw_cells psegs m (A + 504) [CB 648 vjunk] /\ rw_cells psegs m (A + 1152) [CB 56 loc]
    /\ rw_cells psegs m (A + 1208) (zcells svj) /\ length svj = 13%nat.
Proof.
  intros m A junk H.
  pose proof (rw_cells_split_CB psegs m A [] 1312 junk [] [48; 16; 32; 48; 8; 112; 240; 648; 56; 104]%nat H eq_refl) as R.
  cbn [app mk_CB_cells] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R2 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R3 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R4 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R5 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R6 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R7 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R8 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R9 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (rw_cells_cb_words m _ [] 2 _ [] R2) as W2. pose proof (rw_cells_cb_words m _ [] 6 _ [] R4) as W4.
  pose proof (rw_cells_cb_words m _ [] 14 _ [] R6) as W6. pose proof (rw_cells_cb_words m _ [] 13 _ [] R10) as W10.
  cbn [app] in W2, W4, W6, W10. rewrite app_nil_r in W2, W4, W6, W10.
  rewrite bandC_of_zcells in W2 by apply zjunks_length. rewrite bandA_of_zcells in W4 by apply zjunks_length.
  rewrite bandB_of_zcells in W6 by apply zjunks_length.
  do 10 eexists.
  split; [exact R1|].
  split; [eapply u_rw_eqa; [exact W2| lia]|]. split; [apply zjunks_length|].
  split; [eapply u_rw_eqa; [exact R3| lia]|].
  split; [eapply u_rw_eqa; [exact W4| lia]|]. split; [apply zjunks_length|].
  split; [eapply u_rw_eqa; [exact R5| lia]|].
  split; [eapply u_rw_eqa; [exact W6| lia]|]. split; [apply zjunks_length|].
  split; [eapply u_rw_eqa; [exact R7| lia]|].
  split; [eapply u_rw_eqa; [exact R8| lia]|].
  split; [eapply u_rw_eqa; [exact R9| lia]|].
  split; [eapply u_rw_eqa; [exact W10| lia]| apply zjunks_length].
Qed.

(** c0 and the seed as target_run computes them from the config bytes (the plain names; [zbyte_at] = DU/Sp/USpTac) *)
Definition t0_c0 (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t0_seed (L : Z) (cfg : list byte) : Z := if L <? 2 then P_RNG_XOR else Z.lxor (zbyte_at cfg 1) P_RNG_XOR.

Lemma t0_c0_range : forall L cfg, 0 <= t0_c0 L cfg < 256.
Proof. intros. unfold t0_c0. destruct (L =? 0); [lia| apply zbyte_at_range]. Qed.

(** ** tr_T0: target_run's entry -> tramp_alloc_extend's entry (UBSan: cfgA in s1, config_len stored at slot 216 and re-read) *)
Lemma tr_T0 : forall (Q : machine_state -> Prop) (psp lo cfgA L payA PL : Z) (cfg : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrU.img_hi + 1312 <= psp -> psp <= 2^47 -> psp mod 16 = 0 -> stk psegs m lo psp -> lo + 1312 <= psp ->
  0 < cfgA -> cfgA + L < 2^64 -> 0 <= L -> 0 <= payA < 2^64 -> 0 <= PL < 2^64 ->
  u8ro psegs m cfgA cfg -> Z.of_nat (length cfg) = L -> (cfgA + L <= lo \/ psp <= cfgA) -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (scr sc2 sc3 line vjunk loc : list byte) (zC zA zB : list Z) (y12 y13 : word),
     length zC = 2%nat -> length zA = 6%nat -> length zB = 14%nat ->
     rw_cells psegs m' (psp - 1312) [CB 48 scr] ->
     rw_cells psegs m' (psp - 1312 + 48) (bandC_of zC) ->
     rw_cells psegs m' (psp - 1312 + 64) [CB 32 sc2] ->
     rw_cells psegs m' (psp - 1312 + 96) (bandA_of zA) ->
     rw_cells psegs m' (psp - 1312 + 144) [CB 8 sc3] ->
     rw_cells psegs m' (psp - 1312 + 152) (bandB_of (t0_bandB zB payA PL (t0_seed L cfg) L)) ->
     rw_cells psegs m' (psp - 1312 + 264) [CB 240 line] ->
     rw_cells psegs m' (psp - 1312 + 504) [CB 648 vjunk] -> rw_cells psegs m' (psp - 1312 + 1152) [CB 56 loc] ->
     rw_cells psegs m' (psp - 1312 + 1208) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
     stk psegs m' lo (psp - 1312) -> u8ro psegs m' cfgA cfg ->
     munch [(psp - 1312, psp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_T1_ENTRY) (Z_to_bv 64 (psp - 1312)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 cfgA)
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 P_ALLOCINJ_EXTEND) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 psp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 L) (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 P_TARGET_RUN) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros SP0 SPB SP16 ST LO CA0 CB0 LR PR PLR PB PLEN SEP MI K. unfold P_TARGET_RUN, P_ALLOCINJ_EXTEND, P_T1_ENTRY in *.
  pose proof (munch_refl [(psp - 1312, psp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* target_run+0x0: addi sp,-1312 ; carve the frame and lay it out *)
  zstep. carve_frame 1312%nat ST.
  destruct (frame_recast m _ junk FR) as (scr & sc2 & sc3 & line & vjunk & loc & zC & zA & zB & svj & SC & BC & ZCL & S2 & BA & ZAL & S3 & BB & ZBL
                                          & LN & VJ & LC & SV & SVL). clear FR.
  do 14 (destruct svj as [|? svj]; [cbn in SVL; try lia|]); [| cbn in SVL; lia]. unfold zcells in SV. unfold bandB_of in BB.
  unfold bandC_of in BC. unfold bandA_of in BA.
  replace (psp + -1312 + 48) with (psp + -1264) in BC by lia. replace (psp + -1312 + 64) with (psp + -1248) in S2 by lia.
  replace (psp + -1312 + 96) with (psp + -1216) in BA by lia. replace (psp + -1312 + 144) with (psp + -1168) in S3 by lia.
  replace (psp + -1312 + 152) with (psp + -1160) in BB by lia. replace (psp + -1312 + 264) with (psp + -1048) in LN by lia.
  replace (psp + -1312 + 504) with (psp + -808) in VJ by lia. replace (psp + -1312 + 1152) with (psp + -160) in LC by lia.
  replace (psp + -1312 + 1208) with (psp + -104) in SV by lia.
  (* +0x4..+0x34: 13 saves ; +0x38 sd a3,192 ; sd a2,184 ; auipc ; ld rng const ; sd 200 ; mv s1,a0 ; sd a1,216 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* the join +0x94: band B complete but for the seed; s0 = c0 *)
  assert (TAIL : forall (mA : word -> option byte) (c0v seed : Z) (y10 y11 y12 y13 : word),
    c0v = t0_c0 L cfg -> seed = t0_seed L cfg ->
    rw_cells psegs mA (psp + -1160) (bandB_of (t0_bandB zB payA PL seed L)) ->
    rw_cells psegs mA (psp + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (psp + -1312) -> u8ro psegs mA cfgA cfg -> munch [(psp - 1312, psp)] m mA -> wmono psegs m mA -> mem_inv psegs mA ->
    rw_cells psegs mA (psp + -1312) [CB 48 scr] -> rw_cells psegs mA (psp + -1264) (bandC_of zC) ->
    rw_cells psegs mA (psp + -1248) [CB 32 sc2] -> rw_cells psegs mA (psp + -1216) (bandA_of zA) ->
    rw_cells psegs mA (psp + -1168) [CB 8 sc3] -> rw_cells psegs mA (psp + -1048) [CB 240 line] ->
    rw_cells psegs mA (psp + -808) [CB 648 vjunk] -> rw_cells psegs mA (psp + -160) [CB 56 loc] ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (psp + -1312)) gp tp t0 t1 t2 (Z_to_bv 64 c0v) (Z_to_bv 64 cfgA) y10 y11 y12 y13 a4 a5 a6 a7
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x94))) fc None mA (seg_rom psegs))).
  { intros mA c0v seed y10 y11 y12 y13 -> -> BB1 SV1 ST1 PB1 MU1 WM1 MI1 SC1 BC1 S21 BA1 S31 LN1 VJ1 LC1.
    pose proof (t0_c0_range L cfg) as C0R.
    assert (KM :
      evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xc4))) (Z_to_bv 64 (psp + -1312)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 cfgA)
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_tramp_alloc_extend) fc None mA (seg_rom psegs))).
    { replace (psp + -1312) with (psp - 1312) by lia.
      eapply (K mA scr sc2 sc3 line vjunk loc zC zA zB y12 y13 ZCL ZAL ZBL);
        [ replace (psp - 1312) with (psp + -1312) by lia; exact SC1
        | replace (psp - 1312 + 48) with (psp + -1264) by lia; exact BC1
        | replace (psp - 1312 + 64) with (psp + -1248) by lia; exact S21
        | replace (psp - 1312 + 96) with (psp + -1216) by lia; exact BA1
        | replace (psp - 1312 + 144) with (psp + -1168) by lia; exact S31
        | replace (psp - 1312 + 152) with (psp + -1160) by lia; exact BB1
        | replace (psp - 1312 + 264) with (psp + -1048) by lia; exact LN1
        | replace (psp - 1312 + 504) with (psp + -808) by lia; exact VJ1
        | replace (psp - 1312 + 1152) with (psp + -160) by lia; exact LC1
        | replace (psp - 1312 + 1208) with (psp + -104) by lia; unfold saves_cells; exact SV1
        | replace (psp - 1312) with (psp + -1312) by lia; exact ST1| exact PB1| exact MU1| exact WM1| exact MI1]. }
    unfold bandB_of, t0_bandB in BB1. cbn [nth] in BB1.
    (* +0x94 li a1,3 ; ld a0,216 ; bltu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec L 3) as [L3|L3].
    - br_t Br. clear Br. (* +0xb8 li a0,0 ; li a1,0 ; jal *) zstep. zstep. zstep. apply KM.
    - br_f Br. clear Br. (* +0xa0 addi a0,s1,2 ; bgeu a0,a1 (the guard: taken) *) zstep. zstep.
      br_t Br. clear Br. (* +0xac ld a1,216 ; addi a1,-2 ; j ; jal *) zstep. zstep. zstep. zstep.
      replace (L + -2) with (L - 2) by lia. apply KM. }
  (* +0x54 beqz a1 *)
  zstep.
  destruct (Z.eq_dec L 0) as [L0|L0].
  - br_t Br. clear Br. (* +0x90: li s0,0 ; then +0x94 *) zstep.
    eapply (TAIL _ 0 P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
      | unfold bandB_of, t0_bandB, P_RNG_XOR; cbn [nth]; exact BB| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact BC| exact S2| exact BA
      | exact S3| exact LN| exact VJ| exact LC].
  - br_f Br. clear Br.
    (* +0x58 bnez s1 (the guard: taken) *)
    zstep. br_t Br. clear Br.
    (* +0x60 lbu c0 *)
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ cfgA cfg 0 b0 (wa (cfgA + 0)) PB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    zstep.
    (* li a0,1 ; ld a1,216 ; beq a1,a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec L 1) as [L1|L1].
    + br_t Br. clear Br.
      eapply (TAIL _ (bv_unsigned b0) P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
        | unfold bandB_of, t0_bandB, P_RNG_XOR; cbn [nth]; exact BB| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact BC| exact S2| exact BA
        | exact S3| exact LN| exact VJ| exact LC].
    + br_f Br. clear Br.
      (* +0x70 addi a2,s1,1 ; bltu a0,a2 (the guard: taken) *)
      zstep. zstep. br_t Br. clear Br.
      (* +0x7c lbu c1 ; ld const ; xor ; sd 200 ; j *)
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ cfgA cfg 1 b1 (wa (cfgA + 1)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. zstep. zstep.
      eapply (TAIL _ (bv_unsigned b0) (Z.lxor (bv_unsigned b1) P_RNG_XOR));
        [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_ge L 2) ltac:(lia)), ZB1; reflexivity
        | unfold bandB_of, t0_bandB, P_RNG_XOR; cbn [nth]; exact BB| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact BC| exact S2| exact BA
        | exact S3| exact LN| exact VJ| exact LC].
Qed.

(* ===================================================================== *)
(** ** tr_T1: +0xc4 (tramp_alloc_extend's return) -> +0x1ac (the repeat head) *)
(* ===================================================================== *)

(** the run inputs the bands are a function of from here on (Tr2/PSpFrame.pconst): config_len / pay / pay_len / seed are band B
    words 8 4 5 6 (tr_T0 wrote them), cfgA is in s1 *)
Definition t1_k (c0 cfgA : Z) (zs : list Z) : pconst := PCONST c0 cfgA (nth 8 zs 0) (nth 4 zs 0) (nth 5 zs 0) (nth 6 zs 0).

(** [not a1,s6] at +0x198 as the walk computes it (xor with all ones) is band C's ~(SPF+696) *)
Lemma lxor_ones_lnot : forall x, Z_to_bv 64 (Z.lxor x 18446744073709551615) = Z_to_bv 64 (Z.lnot x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- !Z.land_ones by lia. rewrite <- Z.lxor_m1_r. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, (Z.bits_m1 n Hn).
  destruct (Z.ltb_spec n 64) as [Hl|Hl].
  - rewrite !Z.ones_spec_low by lia. reflexivity.
  - rewrite !Z.ones_spec_high by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.

(** the common tail from +0xf8 (after the [dsl_alloc_armed] test): s0 = c0 >> 2, s1 = cfgA, a1 = (c0>>2)&6, a2 = 1024, s8 = PDSL_STATICS;
    band B words 3 (cfgA) and 7 (c0 & 3) already stored *)
Lemma tr_T1_tail : forall (Q : machine_state -> Prop) (SPF c0 cfgA : Z) (zC zA zB : list Z) (stc : list cell)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 ->
  nth 7 zB 0 = Z.land c0 3 -> nth 3 zB 0 = cfgA ->
  rw_cells psegs m (SPF + 48) (bandC_of zC) ->
  rw_cells psegs m (SPF + 96) (bandA_of zA) ->
  rw_cells psegs m (SPF + 152) (bandB_of zB) ->
  rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 48) (const_cellsC SPF) ->
     rw_cells psegs m' (SPF + 96) (const_cells (t1_k c0 cfgA zB) 0 (nth 11 zB 0)) ->
     rw_cells psegs m' (SPF + 152) (const_cellsB (t1_k c0 cfgA zB) (nth 11 zB 0)) ->
     rw_cells psegs m' PDSL_STATICS stc ->
     stdout_ptr_cells m' ->
     munch [(SPF + 48, SPF + 64); (SPF + 96, SPF + 144); (SPF + 152, SPF + 264)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 y8 (Z_to_bv 64 cfgA) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SPF + 696)) (Z_to_bv 64 255)
                (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1080)) (Z_to_bv 64 16) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.shiftr c0 2)) (Z_to_bv 64 cfgA) x10 (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 6)) (Z_to_bv 64 1024)
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xf8))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA Z7 Z3 BC BA BB ST STS SO MI K.
  pose proof (munch_refl [(SPF + 48, SPF + 64); (SPF + 96, SPF + 144); (SPF + 152, SPF + 264)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_REPEAT_HEAD in *.
  unfold bandC_of in BC. unfold bandA_of in BA. unfold bandB_of in BB. rewrite Z7 in BB.
  (* +0xf8 sd 0,104 ; li a0,0 ; ld a3,208 ; addi ; sd 168 ; andi s0,1 ; sd 160 ; sll *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ rewrite (Z.mod_small (Z.land (Z.shiftr c0 2) 6) 64) by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; lia)
        | replace (Z.land (Z.land (Z.shiftr c0 2) 6) 63) with (Z.land (Z.shiftr c0 2) 6)
            by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; destruct CC as [E|[E|[E|E]]]; rewrite E; reflexivity) ].
  change (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) with (cfg_step_max c0).
  (* +0x118 sd 152 *)
  zstep.
  (* +0x11c .. +0x1a8: 36 instructions (constants, the loop registers, bands A and C, words 9 10 12 13 of band B) *)
  do 18 zstep.
  do 18 zstep.
  eapply K; [ | | | exact ST| split; [exact GOT| exact SOP]| exact MU| exact WM| exact MI].
  - unfold const_cellsC, P_VH_OFF. rewrite lxor_ones_lnot in BC. exact BC.
  - unfold const_cells, P_FMT_SNAP, P_FMT_ALLOCS, PDSL_STATICS. exact BA.
  - unfold const_cellsB, t1_k, cfg_repeats, cfg_terse, P_IHDR, PDSL_STATICS, P_FMT_SHORT, P_FNV_BASIS, P_FNV_PRIME.
    cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. rewrite Z3 in BB. exact BB.
Qed.

(** band B with word 3 := cfgA and word 7 := c0 & 3 *)
Definition t1_bandB (zs : list Z) (c0 cfgA : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; cfgA; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; Z.land c0 3; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; nth 12 zs 0; nth 13 zs 0].

Lemma tr_T1 : forall (Q : machine_state -> Prop) (SPF c0 cfgA : Z) (zC zA zB : list Z) (armed far scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= armed < 256 -> 0 <= far < 256 ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
  rw_cells psegs m (SPF + 48) (bandC_of zC) ->
  rw_cells psegs m (SPF + 96) (bandA_of zA) ->
  rw_cells psegs m (SPF + 152) (bandB_of zB) ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 48) (const_cellsC SPF) ->
     rw_cells psegs m' (SPF + 96) (const_cells (t1_k c0 cfgA zB) 0 (nth 11 zB 0)) ->
     rw_cells psegs m' (SPF + 152) (const_cellsB (t1_k c0 cfgA zB) (nth 11 zB 0)) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells (if armed =? 0 then armed else 0) (if armed =? 0 then far else 1) pad1 pad2 scin scout scdict scwin ihdr) ->
     stdout_ptr_cells m' ->
     munch [(SPF + 48, SPF + 64); (SPF + 96, SPF + 144); (SPF + 152, SPF + 264); (PDSL_STATICS, PDSL_STATICS + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 y8 (Z_to_bv 64 cfgA) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SPF + 696)) (Z_to_bv 64 255)
                (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1080)) (Z_to_bv 64 16) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 c0) (Z_to_bv 64 cfgA) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                       x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA AR FR L1 L2 L3 BC BA BB ST SO MI K.
  pose proof (munch_refl [(SPF + 48, SPF + 64); (SPF + 96, SPF + 144); (SPF + 152, SPF + 264); (PDSL_STATICS, PDSL_STATICS + 8)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_T1_ENTRY in *.
  unfold bandB_of in BB. unfold bandC_of in BC. unfold bandA_of in BA. unfold statics_cells in ST.
  (* +0xc4 sd s1,176 ; auipc ; addi s8 ; lbu armed ; andi c0&3 ; sd 208 ; srli s0,2 ; andi a1,6 ; li 1024 ; beqz armed *)
  zstep. zstep. zstep. zstep. cbv beta. rewrite (unsigned_lit8 armed) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec armed 0) as [A0|A1].
  - br_t B. clear B. subst armed.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA zC zA (t1_bandB zB c0 cfgA) _ mx) end;
      [lia| lia| lia| lia| lia| reflexivity| reflexivity| exact BC| exact BA| unfold bandB_of, t1_bandB; cbn [nth]; exact BB| exact ST| reflexivity
      | split; assumption| exact MI|].
    intros m' y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 BC' BA' BB' ST' SO' MU' WM' MI'.
    eapply K; [exact BC'| unfold t1_k, t1_bandB in *; cbn [nth] in *; exact BA'| unfold t1_k, t1_bandB in *; cbn [nth] in *; exact BB'| exact ST'| exact SO'
      | | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  - br_f B. clear B.
    (* +0xec li a0,1 ; sb 0,0(s8) ; sb a0,4(s8) *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA zC zA (t1_bandB zB c0 cfgA) _ mx) end;
      [lia| lia| lia| lia| lia| reflexivity| reflexivity| exact BC| exact BA| unfold bandB_of, t1_bandB; cbn [nth]; exact BB| exact ST| reflexivity
      | split; assumption| exact MI|].
    intros m' y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 BC' BA' BB' ST' SO' MU' WM' MI'.
    replace (armed =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact A1).
    eapply K; [exact BC'| unfold t1_k, t1_bandB in *; cbn [nth] in *; exact BA'| unfold t1_k, t1_bandB in *; cbn [nth] in *; exact BB'| exact ST'| exact SO'
      | | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(* ===================================================================== *)
(** ** Part 2: the segment statement (the UBSan twin of the r2 plain                     ) *)
(* ===================================================================== *)

(** ** pure facts: the decoded mode, slices of the content (as the r2 plain P_S01_T_proof) *)
Lemma land3_mod4 : forall c0, 0 <= c0 < 256 -> Z.land c0 3 = c0 mod 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => Z.land c 3 =? c mod 4)%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_terse_testbit : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = zb (Z.testbit c0 2).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_terse c =? zb (Z.testbit c 2))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_step_max_shiftl : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_step_max c =? Z.shiftl 1024 (2 * ((c / 8) mod 4)))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma bytes_at_skipn : forall m A bs k, bytes_at psegs m A bs -> (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstn : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma zbytes_to_bytes : forall l, zbytes l = to_bytes l.
Proof. reflexivity. Qed.

Lemma sched_ext_firstn_skipn : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_short : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.

Lemma firstn_min_len : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

(**      the 11-15                           [zbyte_at_to_bytes] and its [to_bytes_length] (no built DU twin yet), same text *)
Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(** the call [jal tramp_alloc_extend] at target_run+0xc0, both cases (config_len < 3: the NULL call), over the BUILT
    w2               specs; the block of the r2 plain P_S01_T_proof's EXT assertion as its own lemma (     Qed size) *)
Lemma tramp_ext_u : forall (usp lo A L : Z) (config : list Z) (m1 : word -> option byte) (el : word) (ext : list byte) (FR : bvmap 5 word) (fc : bv 32)
    (gp t0 t1 t2 y12 y13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0v : Z),
  0 <= L -> length config = Z.to_nat L -> length ext = 4096%nat -> 0 < A -> A + 2 + L < 2^64 ->
  (A + 2 + L <= AddrU.d_allocinj_ext \/ AddrU.d_allocinj_ext + 4096 <= A) -> A + 2 + L <= lo -> lo <= usp - 1312 - 16 -> AddrU.img_hi <= lo -> usp - 1312 < 2^64 ->
  stk psegs m1 lo (usp - 1312) ->
  rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegs m1 PAEF_EXT [CB 4096 ext] ->
  u8ro psegs m1 (A + 2) (to_bytes config) -> mem_inv psegs m1 ->
  evt psegs (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
      ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xc4))) (Z_to_bv 64 (usp - 1312)) gp (Z_to_bv 64 RMallocRep.RATP) t0' t1' t2'
                     (Z_to_bv 64 c0v) (Z_to_bv 64 (A + 2)) a0' a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xc4))) fc None m2 (seg_rom psegs)
      /\ munch [(usp - 1312 - ALLOCINJ_EXTEND_DEPTH, usp - 1312); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2
      /\ stk psegs m2 lo (usp - 1312)
      /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
      /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
    (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xc4))) (Z_to_bv 64 (usp - 1312)) gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2
             (Z_to_bv 64 c0v) (Z_to_bv 64 (A + 2))
             (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 AddrU.f_tramp_alloc_extend) fc None m1 (seg_rom psegs)).
Proof.
  intros until c0v. intros L0 CLEN LEXT A0 AL64 AEX ALO LOS LIMG SP64 ST1 AEFc1 AEFd1 PB1 MI1.

  destruct (Z.ltb_spec L 3) as [LT3|GE3].
    - eapply evt_mono; [eapply (allocinj_alloc_extend_null_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext);
        rewrite ?unsigned_lit by lia; [exact ST1| unfold ALLOCINJ_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact MI1| reflexivity| reflexivity]|].
      cbv beta. intros ms2 PO. unfold allocinj_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xc4))) by lia.
      exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
      split; [exact ST2|]. rewrite sched_ext_short by (rewrite CLEN; lia). cbn [zlength length map app Z.of_nat]. split; [exact LC2|].
      exists ext. split; [rewrite LEXT; reflexivity| exact EX2].
    - assert (SRC : bytes_at psegs m1 (A + 2 + 2) (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config)))).
      { apply bytes_at_firstn. rewrite to_bytes_skipn. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
        apply bytes_at_skipn; [| rewrite to_bytes_length, CLEN; lia]. unfold u8ro in PB1. exact PB1. }
      eapply evt_mono; [eapply (allocinj_alloc_extend_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext _ (A + 2 + 2) (L - 2));
        rewrite ?unsigned_lit by lia; [exact ST1| unfold ALLOCINJ_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact SRC
        | rewrite length_firstn, to_bytes_length, length_skipn, CLEN; lia| unfold PAEF_EXT; unfold zlength in *; lia| left; unfold ALLOCINJ_EXTEND_DEPTH; unfold zlength in *; lia| exact MI1| reflexivity| reflexivity| lia| lia| lia]|].
      cbv beta. intros ms2 PO. unfold allocinj_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xc4))) by lia.
      exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
      split; [exact ST2|].
      assert (ES : sched_ext config = firstn 4096 (skipn 2 config)) by (apply sched_ext_firstn_skipn; rewrite CLEN; lia).
      assert (EL : zlength (sched_ext config) = Z.min (L - 2) 4096) by (rewrite ES; unfold zlength; rewrite length_firstn, length_skipn, CLEN; lia).
      rewrite EL. split; [exact LC2|].
      exists (skipn (Z.to_nat (Z.min (L - 2) 4096)) ext). split; [rewrite length_skipn, LEXT; unfold zlength in EL; lia|].
      rewrite ES.
      replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config))) with (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config))); [exact EX2|].
      unfold to_bytes. rewrite <- firstn_map. rewrite (firstn_min_len 4096%nat). f_equal. rewrite length_map, length_skipn, CLEN. lia.
Qed.

Section FrT.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation mem := (word -> option byte).

  (**      the 11-15                           [presP_trans] over the UBSan r2 vocabulary (no built DU twin yet), same text *)
  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (**      the 11-15 D17b/DP/Sp/P_fr_lib.v:297 [presP_of_munch2] over the UBSan r2 vocabulary (window: the r2 UBSan frame 1312) *)
  Lemma presP_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1312) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + 1312 <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; clear -H1 H2 AL CE LS; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      apply OUT; clear -Hr R1 R4 R5 AL CE LS; lia.
    - apply OUT; clear -HC NU AL CE LS; lia.
  Qed.

  (** the fixed statement with the one extra premise LO_FRAME (     the built D17b/DU/RDriver_iface.PTARGET_RUN_STACK is the
      11-15 1200 + 65536; P_TR_FRAME + ARM_STACK_P = 1312 + 65536 is what pactx_ok needs).  Text = U_S01_T.frag_T_stmtP but
      the premise after [lo <= bv_unsigned sp - PTARGET_RUN_STACK]. *)
  Definition frag_T_stmtP_lo : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (st : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
      RHEAP st LB m -> In (p, A, cap) LB ->
      bytes_at psegs m A (zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
      bitmap = hdr_bitmap L content ->
      allocinj_cells0 psegs PAEF_BLOCK PAEF_EXT m bitmap -> dslc_cells0 m ->
      rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
      lo + P_TR_FRAME + ARM_STACK_P <= bv_unsigned sp ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
      mem_inv psegs m -> frm0 fc ->
      stdout_file m (ps_so st) ->
      tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
      let config := hdr_config L content in
      let payload := hdr_payload L content in
      let F := ACTX (bv_unsigned sp - P_TR_FRAME) (bv_unsigned gp) (p, A, cap) LB (A + 6 + L) (A + 2) lo AB (t_pconst A L content config) in
      let c0 := nth 0 config 0 in
      let K := SPC payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) in
      let sv := SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
      evt psegs
        (fun ms' => exists (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (s : pslots),
             ms' = MS (hregsP F 0 x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR' (wz P_REPEAT_HEAD) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ RepHeadP F (init_dstate TGT bitmap config payload) st m'
             /\ spriv F s sv m' /\ slots_inv F K s /\ flags_slots s false /\ spctx_ok F K
             /\ presP F (winF F) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ptarget_run_entry) fc None m (seg_rom psegs)).

  Lemma frag_T_proof_lo : frag_T_stmtP_lo.
  Proof.
    unfold frag_T_stmtP_lo. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM AEF0 DSLC AUX SAB AB47 ST CE LO LOF ERR UP UR MEMI FRM SO TP SP16 A0 A1 A2 A3. cbv zeta.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (HPE : PAEF_EXT = AddrU.d_allocinj_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrU.d_allocinj_armed) by reflexivity.
    (* context facts *)
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    unfold PTARGET_RUN_STACK in LO.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (SPF16 : (usp - 1312) mod 16 = 0) by (rewrite Zminus_mod, SP16; reflexivity).
    assert (LEN : length (zbytes content) = length content) by (unfold zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
    (* the config bytes at A + 2, the payload bytes at A + 6 + L *)
    assert (CFGB : bytes_at psegs m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstn, to_bytes_skipn, <- zbytes_to_bytes. apply bytes_at_firstn.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegs m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipn, <- zbytes_to_bytes.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    change (wz ptarget_run_entry) with (Z_to_bv 64 P_TARGET_RUN).
    unfold wz.
    (* T0: prologue to tramp_alloc_extend's entry *)
    eapply (tr_T0 _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_length, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr sc2 sc3 line vjunk loc zC zA zB y12 y13 ZCL ZAL ZBL SC BC S2 BAd S3 BB LN VJ LOC SV ST1 PB1 MU1 WM1 MI1.
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RATP, P_ALLOCINJ_EXTEND, P_T1_ENTRY in *.
    assert (HPS' : PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity. assert (HPE' : PAEF_EXT = AddrU.d_allocinj_ext) by reflexivity.
    assert (HPB' : PAEF_BLOCK = AddrU.d_allocinj_armed) by reflexivity.
    (* what survives the prologue's frame writes *)
    assert (T1f : forall A1 cs, rw_cells psegs m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1312 \/ usp <= A1 -> rw_cells psegs m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); cbn; lia).
    assert (AEFd1 : rw_cells psegs m1 PAEF_EXT [CB 4096 ext]) by (apply (T1f _ _ AEFd); change (Z.of_nat (cells_size _)) with 4096; lia).
    (* tramp_alloc_extend: the two cases (lemma tramp_ext_u) *)
    eapply evt_cut; [eapply (tramp_ext_u usp lo A L config m1 el ext FR fc gp t0 t1 t2 y12 y13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
      [lia| exact CLEN| exact LEXT| lia| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia| lia| lia| lia
      | exact ST1| exact AEFc1| exact AEFd1| exact PB1| exact MI1]|]. cbv beta.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold ALLOCINJ_EXTEND_DEPTH in MU2.
    assert (T2f : forall A1 cs, rw_cells psegs m1 A1 cs ->
              disjoint_from [(usp - 1312 - 16, usp - 1312); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (EC0 : t0_c0 L (to_bytes config) = c0).
    { unfold t0_c0, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    rewrite EC0.
    assert (ESEED : t0_seed L (to_bytes config) = seed_of (nth 1 config 0)).
    { unfold t0_seed, seed_of, P_RNG_XOR. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. cbn. reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat].
        assert (B1 : 0 <= nth 1 config 0 < 256) by (exact (proj1 (Forall_forall _ _) FBCF _ (@nth_In _ 1 config 0 ltac:(rewrite CLEN; lia)))).
        rewrite Z.lxor_comm. destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 config 0)) 0) as [E0|NE]; [| reflexivity].
        exfalso. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. lia. }
    set (zB2 := t0_bandB zB (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config)) L) in *.
    assert (BC2 : rw_cells psegs m2 (usp - 1312 + 48) (bandC_of zC)).
    { apply (T2f _ _ BC). unfold bandC_of. cbn. pose proof ATOP_lo as AL0. lia. }
    assert (BA2 : rw_cells psegs m2 (usp - 1312 + 96) (bandA_of zA)).
    { apply (T2f _ _ BAd). unfold bandA_of. cbn. pose proof ATOP_lo as AL0. lia. }
    assert (BB2 : rw_cells psegs m2 (usp - 1312 + 152) (bandB_of zB2)).
    { apply (T2f _ _ BB). unfold bandB_of. cbn. pose proof ATOP_lo as AL0. lia. }
    assert (STC2 : rw_cells psegs m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PTARGET_RUN_STACK in *; assert (PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity; lia)). cbn. assert (PAEF_EXT = AddrU.d_allocinj_ext) by reflexivity. assert (PAEF_BLOCK = AddrU.d_allocinj_armed) by reflexivity. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; lia| apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; lia]. }
    change (addr! (AddrU.f_target_run + 0xc4)) with P_T1_ENTRY.
    eapply (tr_T1 _ (usp - 1312) c0 (A + 2) zC zA zB2 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| exact SPF16| exact C0R| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BC2| exact BA2| exact BB2
      | unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y5 y6 y7 y8 y11 y12' y13' y14 y15 y16 y17 BC3 BA3 BB3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    assert (T3f : forall A1 cs, rw_cells psegs m2 A1 cs ->
              disjoint_from [(usp - 1312 + 48, usp - 1312 + 64); (usp - 1312 + 96, usp - 1312 + 144); (usp - 1312 + 152, usp - 1312 + 264);
                             (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    (* the heap predicate across the three footprints *)
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
      constructor; [right; left; cbn; lia| constructor]. }
    (* the bands after T1 are the spine's PCONSTS over [t_pconst] *)
    assert (EK : t1_k c0 (A + 2) zB2 = t_pconst A L content config).
    { unfold zB2, t1_k, t0_bandB, t_pconst. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BA3, BB3.
    unfold hregsP, lregsP, plregs, wz, P_VH_OFF, P_VH_END. cbn [ac_sp ac_gp ac_cfg ac_pay ac_lo ac_ab ac_buf ac_lb ac_k]. rewrite (MState.Z_to_bv_bv_unsigned gp).
    eexists (Z_to_bv 64 P_T1_ENTRY), y5, y6, y7, y8, (Z_to_bv 64 (A + 2)), y11, y12', y13', y14, y15, y16, y17,
            s2, s5, u3, u4, u5, u6, FR, fc, m3, (PSL 0 (nth 11 zB2 0)).
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { (* RepHeadP *)
      split; [| split; [| split]].
      - exists [CB 648 vjunk]. split; [| reflexivity].
        apply (T3f _ _ ltac:(apply (T2f _ _ VJ); cbn; lia)). cbn. lia.
      - exists 0, 1, p1, p2. cbn [Z.eqb] in STC3. repeat (split; [first [lia| assumption]|]). unfold PDSL_STATICS. exact STC3.
      - exact HP3.
      - exists errv. cbn [d_sched32 d_alloc_n d_cfg d_prog init_dstate fresh_dstate dtD_limits dtD_init zlib_targetDP zlib_targetD].
        unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP.
        split. { split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFa); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFb); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ LC2); cbn; lia|].
                 exists rest. split; [exact LR2|]. apply (T3f _ _ EX2). change (Z.of_nat (cells_size _)) with 4096.
                 cbn [disjoint_from]. unfold PDSL_STATICS, PAEF_EXT. clear - CE LO AL. lia. }
        split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F1); cbn; lia)); cbn; lia)); cbn; lia|]. split; [exact F2|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F3); cbn; lia)); cbn; lia)); cbn; lia| auto]. }
        assert (TB : forall A1 bs, bytes_at psegs m A1 bs -> A <= A1 -> A1 + Z.of_nat (length bs) <= A + cap -> bytes_at psegs m3 A1 bs).
        { intros A1 bs H B1 B2. eapply bytes_at_transport; [| exact MU3| cbn; lia]. eapply bytes_at_transport; [| exact MU2| cbn; lia].
          eapply bytes_at_transport; [exact H| exact MU1| cbn; lia]. }
        split; [apply (TB _ _ PAYB); [lia| rewrite to_bytes_length; unfold zlength in *; lia]|].
        split; [apply (TB _ _ CFGB); [lia| rewrite to_bytes_length, CLEN; unfold zlength in *; lia]|].
        cbn [ac_buf ac_cfg ac_pay ac_sp ac_lo ac_ab ac_lb blk_addr blk_size fst snd]. split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|].
        split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ ERR); cbn; lia)); cbn; lia)); cbn; lia|].
        split; [exact UP3|].
        split. { unfold prelro_cells0, harness_cells, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR a Ha).
                 transitivity (m2 (wz a)); [apply MU3| transitivity (m1 (wz a)); [apply MU2| apply MU1]]; unfold wz; rewrite unsigned_lit by lia; cbn; lia. }
        split; [exact MI3|]. split; [eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]|].
        eapply rauxv_ok_frame; [| exact MU3| exact WM3| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]]].
        eapply rauxv_ok_frame; [| exact MU2| exact WM2| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]].
        eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn; lia| constructor]]. }
    split.
    { (* spriv *)
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      - exists scr. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; lia)). cbn. lia.
      - exists sc2. apply (T3f _ _ ltac:(apply (T2f _ _ S2); cbn; lia)). cbn. lia.
      - exists sc3. apply (T3f _ _ ltac:(apply (T2f _ _ S3); cbn; lia)). cbn. lia.
      - unfold PCONSTS. cbn [ps_af ps_rep]. split; [exact BC3| split; [exact BA3| exact BB3]].
      - exists line. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; lia)). cbn. lia.
      - exists loc. apply (T3f _ _ ltac:(apply (T2f _ _ LOC); cbn; lia)). cbn. lia.
      - unfold sv_cells. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1].
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; lia)). cbn. lia. }
    split.
    { (* slots_inv *)
      unfold slots_inv, t_pconst. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4 by exact C0R. lia. }
      split; [apply cfg_terse_testbit; exact C0R|]. split; [apply cfg_step_max_shiftl; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    { (* spctx_ok *)
      unfold spctx_ok, pactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max]. unfold P_TR_FRAME, ARM_STACK_P.
      split. { split; [exact SPF16|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47| exact INB]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftl by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
    (* presP *)
    eapply presP_trans; [| eapply presP_trans].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1|].
      constructor; [left; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP1| exact CE| lia| exact MU2| exact WM2|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP2| exact CE| lia| exact MU3| exact WM3|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
      constructor; [right; cbn; lia| constructor].
  Qed.

  (** THE segment statement U_S01_T.frag_T_stmtP: from the inner lemma, LO_FRAME from the C2 stack bound
      (                   C2: D17b/DU/RDriver_iface.PTARGET_RUN_STACK = 1312 + 65536) *)
  Lemma frag_T_proof : frag_T_stmtP zstepD zkill_def zkill_inf zser_def zser_inf.
  Proof.
    unfold frag_T_stmtP. intros until bitmap. intros HP INB BA FBC LC CAP L0 L6 EBM AEF0 DSLC AUX SAB AB47 ST CE LO.
    pose proof frag_T_proof_lo as H. unfold frag_T_stmtP_lo in H.
    apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap
              HP INB BA FBC LC CAP L0 L6 EBM AEF0 DSLC AUX SAB AB47 ST CE LO).
    unfold PTARGET_RUN_STACK, P_TR_FRAME, ARM_STACK_P in *. lia.
  Qed.
End FrT.
