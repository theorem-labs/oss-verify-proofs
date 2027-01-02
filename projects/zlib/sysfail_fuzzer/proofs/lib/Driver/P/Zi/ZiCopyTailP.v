(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP ZiCopyP ZiCopyWalkP ZiCopyWalkPLem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require H_uwrunP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma sll_wbits23 : forall w, 0 <= w <= 23 -> Z.shiftl 1 (Z.land w 63) = 2^w.
Proof.
  intros w H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  apply Z.shiftl_1_l.
Qed.

Lemma shl32_pow23 : forall w, 0 <= w <= 23 -> shl32 1 w = 2^w.
Proof.
  intros w H. unfold shl32, wrap32. rewrite Z.shiftl_1_l. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. apply Z.mod_small.
  assert (2^w <= 2^23) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma sllw_pow23 : forall w, 0 <= w <= 23 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2^w.
Proof.
  intros w H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (2^w <= 2^23) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma issued_dist_in : forall S NB lp dp, in_codes S lp ->
  rebase_issued_dist S NB lp dp = NB + IS_CODES + (dp - codes_lo S).
Proof.
  intros S NB lp dp [H1 H2]. unfold rebase_issued_dist.
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
Qed.

Lemma issued_dist_out : forall S NB lp dp, ~ in_codes S lp -> rebase_issued_dist S NB lp dp = dp.
Proof.
  intros S NB lp dp H. unfold rebase_issued_dist, in_codes in *.
  destruct (Z.leb_spec (codes_lo S) lp); destruct (Z.leb_spec lp (codes_last S)); cbn; try reflexivity. lia.
Qed.

Section T.
  Context {rc : runConstT}.

  


  

  Lemma ld_stepP : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (S NS lc dc : Z),
    0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
    (NS + 7176 <= S \/ S + 7176 <= NS) ->
    rw_cells psegsS m (S + 128) [C8 (Z_to_bv 64 dc)] ->
    rw_cells psegsS m (NS + 120) [C8 (Z_to_bv 64 lc)] -> rw_cells psegsS m (NS + 128) [C8 (Z_to_bv 64 dc)] ->
    mem_inv psegsS m ->
    (forall (a2' a3' a4' : word) (m' : mem), munch [(NS + 120, NS + 136)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (NS + 120) [C8 (Z_to_bv 64 (rebase S NS lc))] ->
       rw_cells psegsS m' (NS + 128) [C8 (Z_to_bv 64 (rebase_issued_dist S NS lc dc))] ->
       evt psegsS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (S + 1384)) a2' a3' a4'
                  a5 a6 a7 s2 s3 s4 (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x198))) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (S + 1384)) (Z_to_bv 64 lc) a3 a4
               a5 a6 a7 s2 s3 s4 (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x168))) fc None m (seg_rom psegsS)).
  Proof.
    intros until dc. intros S0 SH N0 NH LC0 DC0 DJ SD CL CD MI K.
    pose proof (munch_refl [(NS + 120, NS + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep.
    destruct (Z_lt_le_dec lc (S + 1384)) as [L1|L1].
    - bt BB1.
      assert (NI : ~ in_codes S lc)
        by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
      eapply K; [exact MU| exact WM| exact MI| |].
      + rewrite (rebase_out S NS lc) by exact NI. exact CL.
      + rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
    - bf BB1.
       
      zstep. zstep. zstep.
      destruct (Z_lt_le_dec (S + 7156) lc) as [L2|L2].
      + bt BB2.
        assert (NI : ~ in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_out S NS lc) by exact NI. exact CL.
        * rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
      + bf BB2.
        assert (IC : in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_in S NS lc) by exact IC. unfold codes_lo, IS_CODES.
          match type of CL with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
            replace v with (NS + 1384 + (lc - (S + 1384))) in CL by lia end.
          exact CL.
        * rewrite (issued_dist_in S NS lc dc) by exact IC. unfold codes_lo, IS_CODES.
          match type of CD with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
            replace v with (NS + 1384 + (dc - (S + 1384))) in CD by lia end.
          exact CD.
  Qed.

   
  Definition wlen (W wbits : Z) : Z := if W =? 0 then 0 else 2^wbits.
  Definition WALL (dst NS W wbits : Z) : list (Z * Z) := [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)].

  

  Lemma copy_tailP : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (src dst S NS W win wbits whave mode lc dc nx za zf opq : Z)
      (z0 z1 dj b1 b2 b2' b3 b4 b5 body wb wbody : list byte),
      0 < src -> src + 112 <= 2^47 -> 0 < dst -> dst + 112 <= 2^47 -> dst mod 8 = 0 ->
      0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> NS mod 8 = 0 ->
      0 <= wbits < 2^32 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (W = 0 <-> win = 0) -> 0 <= W -> 0 <= win ->
      (W <> 0 -> 0 <= wbits <= 23 /\ W + 2^wbits <= 2^47 /\ win + 2^wbits <= 2^47 /\ 0 <= whave <= 2^wbits) ->
      (dst + 112 <= src \/ src + 112 <= dst) -> (dst + 112 <= S \/ S + 7176 <= dst) -> (dst + 112 <= NS \/ NS + 7176 <= dst) ->
      (NS + 7176 <= src \/ src + 112 <= NS) -> (NS + 7176 <= S \/ S + 7176 <= NS) ->
      (W <> 0 -> (dst + 112 <= win \/ win + 2^wbits <= dst) /\ (dst + 112 <= W \/ W + 2^wbits <= dst)
                 /\ (NS + 7176 <= win \/ win + 2^wbits <= NS) /\ (NS + 7176 <= W \/ W + 2^wbits <= NS)
                 /\ (W + 2^wbits <= S \/ S + 7176 <= W) /\ (W + 2^wbits <= win \/ win + 2^wbits <= W)) ->
      rw_cells psegsS m src (zs_cells z0 S za zf opq z1) ->
      rw_cells psegsS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      rw_cells psegsS m dst [CB 112 dj] -> rw_cells psegsS m NS [CB (Z.to_nat 7176) body] ->
      (W <> 0 -> rw_cells psegsS m win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegsS m W [CB (Z.to_nat (2^wbits)) wbody]) ->
      mem_inv psegsS m ->
      (forall (ra' t0' t1' t2' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         munch (WALL dst NS W wbits) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
          
         rw_cells psegsS m' NS (is_cells dst mode b1 wbits b2 whave b2' W b3 (rebase S NS lc) (rebase_issued_dist S NS lc dc) b4
                                 (NS + (nx - S)) b5) ->
         rw_cells psegsS m' dst (zs_cells z0 NS za zf opq z1) ->
         (W <> 0 -> rw_cells psegsS m' W [CB (Z.to_nat (2^wbits))
                                           (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]) ->
          
         evt psegsS Q (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 dst) a1' (Z_to_bv 64 0)
                    a3' a4' a5' a6' a7'
                    (Z_to_bv 64 W) (Z_to_bv 64 src) (Z_to_bv 64 dst) (Z_to_bv 64 8192) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0xf4))) fc None m' (seg_rom psegsS))) ->
      evt psegsS Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 W) (Z_to_bv 64 src) (Z_to_bv 64 dst) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x138))) fc None m (seg_rom psegsS)).
  Proof.
    intros until wbody. intros SR0 SRH D0 DH D8 S0 SH N0 NH N8 WB NX LC DC WIFF W0 WN0 WINP DJ1 DJ2 DJ3 DJ4 DJ5 DJW
      ZS IS DST NSB WCELLS MI K.
    pose proof (munch_refl (WALL dst NS W wbits) m) as MUA. pose proof (wmono_refl psegsS m) as WMA.
     
    assert (ISh : hide (rw_cells psegsS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS. clear IS.
    assert (NSBh : hide (rw_cells psegsS m NS [CB (Z.to_nat 7176) body])) by exact NSB. clear NSB.
    assert (WCh : hide (W <> 0 -> rw_cells psegsS m win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegsS m W [CB (Z.to_nat (2^wbits)) wbody]))
      by exact WCELLS. clear WCELLS.
     
    zstep. zstep. zstep.
    eapply memcpy_Z with (D := dst) (Sr := src) (n := 112) (src := cells_bytes (zs_cells z0 S za zf opq z1)) (junk := dj);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ ZS)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact ZS); reflexivity| exact DST| lia| exact MI|].
    intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m1 MU1 WM1 MI1 DST1 SRC1.
    clear DST SRC1 MI.
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x144)))) with (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x144)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) dst (dst + 112) ltac:(left; reflexivity)) MU1)) as MUA1.
    pose proof (wmono_trans psegsS _ _ _ WMA WM1) as WMA1. clear MUA WMA.
    assert (IS1 : rw_cells psegsS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU1| exact WM1| cbn; lia]). clear ISh.
     
    assert (NSB1 : rw_cells psegsS m1 NS [CB (Z.to_nat 7176) body])
      by (eapply rw_cells_transport_n; [apply cb_size; lia| exact NSBh| exact MU1| exact WM1|
            cbn [disjoint_from]; clear - DJ3 N0 NH D0 DH; lia]). clear NSBh.
    assert (WC1 : hide (W <> 0 -> rw_cells psegsS m1 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegsS m1 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WCh |- *. intros WNZ. destruct (WCh WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
       
      split; [eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C1| exact MU1| exact WM1|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]|
              eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C2| exact MU1| exact WM1|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]]. }
    clear WCh.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply memcpy_Z with (D := NS) (Sr := S) (n := 7176)
                         (src := cells_bytes (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
                         (junk := body);
      [lia| lia| lia| lia| lia| exact (rw_cells_bytes_at _ _ _ _ IS1)
      | rewrite cells_bytes_length by (eapply rw_cells_wf; exact IS1); reflexivity| exact NSB1| lia| exact MI1|].
    intros t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m2 MU2 WM2 MI2 NSC SRC2.
    clear NSB1 SRC2 MI1.
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x158)))) with (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x158)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    pose proof (munch_trans _ _ _ _ MUA1 (munch_weaken _ _ _ _ (sub_fp_in (WALL dst NS W wbits) NS (NS + 7176) ltac:(right; left; reflexivity)) MU2)) as MUA2.
    pose proof (wmono_trans psegsS _ _ _ WMA1 WM2) as WMA2. clear MUA1 WMA1.
    assert (IS2 : rw_cells psegsS m2 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply rw_cells_transport_n; [apply is_cells_size| exact IS1| exact MU2| exact WM2| cbn; lia]). clear IS1.
    assert (WC2 : hide (W <> 0 -> rw_cells psegsS m2 win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegsS m2 W [CB (Z.to_nat (2^wbits)) wbody])).
    { unfold hide in WC1 |- *. intros WNZ. destruct (WC1 WNZ) as [C1 C2]. destruct (WINP WNZ) as (WB15 & WH & WNH & WHL).
      destruct (DJW WNZ) as (E1 & E2 & E3 & E4 & E5 & E6).
       
      split; [eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C1| exact MU2| exact WM2|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]|
              eapply rw_cells_transport_n; [apply cb_size; clear - WHL; lia| exact C2| exact MU2| exact WM2|
                                            cbn [disjoint_from]; clear - E1 E2 E3 E4 WB15 WHL; lia]]. }
    clear WC1.
     
    assert (DST2 : rw_cells psegsS m2 dst (zs_cells z0 S za zf opq z1)).
    { eapply rw_cells_transport_n; [apply zs_cells_size| | exact MU2| exact WM2| cbn; lia].
      eapply recast_CB; [exact DST1| eapply rw_cells_wf; exact ZS| reflexivity| reflexivity]. }
    clear DST1.
    assert (NS2 : rw_cells psegsS m2 NS (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
      by (eapply recast_CB; [exact NSC| eapply rw_cells_wf; exact IS2| reflexivity| reflexivity]).
    clear NSC.
     
    apply is_cells_split in IS2.
    destruct IS2 as (I_STRM & I_MODE & I_B1 & I_WB & I_B2 & I_WH & I_B2' & I_WIN & I_B3 & I_LC & I_DC & I_B4 & I_NX & I_B5).
    clear I_STRM I_MODE I_B1 I_B2 I_B2' I_B3 I_B4 I_B5.
    apply is_cells_split in NS2.
    destruct NS2 as (N_STRM & N_MODE & N_B1 & N_WB & N_B2 & N_WH & N_B2' & N_WIN & N_B3 & N_LC & N_DC & N_B4 & N_NX & N_B5).
    assert (N_B5h : hide (rw_cells psegsS m2 (NS + 168) [CB 7008 b5])) by exact N_B5. clear N_B5.
    apply zs_cells_split in DST2. destruct DST2 as (D_Z0 & D_ST & D_ZA & D_ZF & D_OP & D_Z1).
    clear ZS.
    assert (DJ1h : hide (dst + 112 <= src \/ src + 112 <= dst)) by exact DJ1. clear DJ1.
     
    pose proof (munch_refl [(NS, NS + 168); (dst, dst + 112); (W, W + wlen W wbits)] m2) as MUF.
    pose proof (munch_refl [(NS, NS + 168)] m2) as MUH.
    pose proof (wmono_refl psegsS m2) as WMF. unfold WALL in MUA2.
     
    zstep. zstep. zstep. zstep.
    

    eapply ld_stepP with (dc := dc);
      [lia| lia| lia| lia| lia| lia| lia| exact I_DC| exact N_LC| exact N_DC| exact MI2|].
    intros a2d a3d a4d m4 MU4 WM4 MI4 NLC4 NDC4. clear N_LC N_DC MI2.
    assert (MUA4 : munch [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)] m m4)
      by (eapply munch_trans; [exact MUA2| eapply munch_weaken; [| exact MU4]; subfp]).
    assert (MUF4 : munch [(NS, NS + 168); (dst, dst + 112); (W, W + wlen W wbits)] m2 m4)
      by (eapply munch_trans; [exact MUF| eapply munch_weaken; [| exact MU4]; subfp]).
    pose proof (wmono_trans psegsS _ _ _ WMA2 WM4) as WMA4. pose proof (wmono_trans psegsS _ _ _ WMF WM4) as WMF4.
    assert (MUH4 : munch [(NS, NS + 168)] m2 m4)
      by (eapply munch_trans; [exact MUH| eapply munch_weaken; [| exact MU4]; subfp]).
    clear MUA2 MUF MUH WMA2 WMF.
    match type of MU4 with munch _ ?m0x _ => xport_all m0x m4 MU4 WM4 end. clear MU4 WM4.
     
    zstep. zstep. zstep. zstep. zstep.
    match type of N_NX with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] =>
      replace v with (NS + (nx - S)) in N_NX by lia end.
     
    destruct (Z.eq_dec W 0) as [WZ|WNZ].
    - 

      subst W. clear MUH4. zstep. bt BW.
      zstep. zstep. zstep. zstep.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        

        assert (N_B5 : rw_cells psegsS mm (NS + 168) [CB 7008 b5])
          by (eapply (rw_cells_transport_n _ _ _ _ _ 7008); [reflexivity| exact N_B5h| exact MUF4| exact WMF4|
                cbn [disjoint_from]; change (wlen 0 wbits) with 0; clear - N0 DJ3; lia])
      end.
      eapply K.
      + unfold WALL. exact MUA4.
      + exact WMA4.
      + exact MI4.
      + apply is_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + apply zs_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + intros H; exfalso; apply H; reflexivity.
    -  
      destruct (WINP WNZ) as (WB15 & WH & WNH & WHL0 & WHL).
      assert (WHV : 0 <= whave < 2^32)
        by (pose proof (Z.pow_le_mono_r 2 wbits 23 ltac:(lia) ltac:(lia)) as PWM; change (2^23) with 8388608 in PWM;
            clear - WHL0 WHL PWM; lia).    
      assert (EH : hide ((dst + 112 <= win \/ win + 2^wbits <= dst) /\ (dst + 112 <= W \/ W + 2^wbits <= dst)
                 /\ (NS + 7176 <= win \/ win + 2^wbits <= NS) /\ (NS + 7176 <= W \/ W + 2^wbits <= NS)
                 /\ (W + 2^wbits <= S \/ S + 7176 <= W) /\ (W + 2^wbits <= win \/ win + 2^wbits <= W))) by exact (DJW WNZ).
      clear DJW WINP.
       
      assert (DJh : hide ((dst + 112 <= S \/ S + 7176 <= dst) /\ (NS + 7176 <= src \/ src + 112 <= NS) /\ (NS + 7176 <= S \/ S + 7176 <= NS)))
        by (unfold hide; exact (conj DJ2 (conj DJ4 DJ5))).
      clear DJ2 DJ4 DJ5 I_LC I_DC I_NX.
      zstep. bf BW.
      zstep. rewrite (zx32_small whave) by lia.
      zstep. zstep. zstep.
       
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mW end.
      clear I_WB I_WIN I_WH.
      assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; lia).
      assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; lia).
      assert (WL : wlen W wbits = 2^wbits) by (unfold wlen; rewrite (proj2 (Z.eqb_neq W 0) WNZ); reflexivity).
      rewrite WL in MUA4, MUF4.
      assert (WC5 : rw_cells psegsS mW win [CB (Z.to_nat (2^wbits)) wb] /\ rw_cells psegsS mW W [CB (Z.to_nat (2^wbits)) wbody]).
      { unfold hide in WC2, EH. destruct (WC2 WNZ) as [C1 C2]. destruct EH as (E1 & E2 & E3 & E4 & E5 & E6).
        split.
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C1| exact MUH4| exact WMF4| cbn [disjoint_from]; lia].
        - eapply rw_cells_transport_n; [apply cb_size; lia| exact C2| exact MUH4| exact WMF4| cbn [disjoint_from]; lia]. }
      clear WC2. destruct WC5 as [C1 C2].
       
      assert (E6 : W + 2^wbits <= win \/ win + 2^wbits <= W) by (unfold hide in EH; exact (proj2 (proj2 (proj2 (proj2 (proj2 EH)))))).
       
      assert (BLw : length wbody = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C2) as WF; cbn in WF; tauto).
      assert (BLs : length wb = Z.to_nat (2^wbits)) by (pose proof (rw_cells_wf _ _ _ C1) as WF; cbn in WF; tauto).
      rewrite <- BLw in C2.
      destruct (H_uwrunP.cb_split3P mW W wbody 0 (Z.to_nat whave) C2 ltac:(lia)) as (WA & WMID & WCC).
      cbn [skipn firstn Nat.add] in WMID, WCC. rewrite Z.add_0_r in WMID, WCC. rewrite Z2Nat.id in WCC by lia.
      assert (SRCB : bytes_at psegsS mW win (firstn (Z.to_nat whave) wb)).
      { pose proof (rw_cells_bytes_at _ _ _ _ C1) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
        rewrite <- (firstn_skipn (Z.to_nat whave) wb) in BW0. apply bytes_at_app in BW0. exact (proj1 BW0). }
      eapply (H_uwrunP.memcpy_Z0P Q mW F fc) with (D := W) (Sr := win) (n := whave) (src := firstn (Z.to_nat whave) wb)
                                                (junk := firstn (Z.to_nat whave) wbody);
        [lia| lia| lia| lia| lia| exact SRCB| rewrite length_firstn; lia| exact WMID| lia| exact MI4|].
      intros t0c t1c t2c a1w a2w a3w a4w a5w a6w a7w t3c t4c t5c t6c m6 MU6 WM6 MI6 WC6 SRC6.
      clear C1 SRC6 MI4 SRCB WMID.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x1c0)))) with (Z_to_bv 64 (addr! (AddrPS.f_inflateCopy + 0x1c0)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (WCC6 : rw_cells psegsS m6 (W + whave) [CB (length wbody - 0 - Z.to_nat whave) (skipn (Z.to_nat whave) wbody)])
        by (eapply rw_cells_transport; [exact WCC| exact MU6| exact WM6| cbn; lia]).
      assert (WN6 : rw_cells psegsS m6 W [CB (Z.to_nat (2^wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)]).
      { assert (LF : length (firstn (Z.to_nat whave) wb) = Z.to_nat whave) by (rewrite length_firstn; lia).
        replace (Z.to_nat (2^wbits))
          with (length (@nil byte ++ firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody))
          by (rewrite !length_app, length_skipn, LF; cbn [length]; lia).
        apply (H_uwrunP.cb_merge3P m6 W [] (firstn (Z.to_nat whave) wb) (skipn (Z.to_nat whave) wbody)).
        - cbn [length]. apply H_uwrunP.rw_cells_CB0P. lia.
        - cbn [length]. rewrite LF. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact WC6.
        - cbn [length]. rewrite LF, length_skipn. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z2Nat.id by lia.
          replace (length wbody - Z.to_nat whave)%nat with (length wbody - 0 - Z.to_nat whave)%nat by lia. exact WCC6. }
      clear WC6 WCC6 WCC WA C2 E6.
      assert (WC6h : hide (rw_cells psegsS m6 W [CB (Z.to_nat (2^wbits))
                                                 (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)])) by exact WN6.
      clear WN6.
      unfold hide in EH. destruct EH as (_ & E2 & _ & E4 & _ & _).
      assert (MUA6 : munch [(dst, dst + 112); (NS, NS + 7176); (W, W + 2^wbits)] m m6)
        by (eapply munch_trans; [exact MUA4| eapply munch_weaken; [| exact MU6]; subfp]).
      assert (MUF6 : munch [(NS, NS + 168); (dst, dst + 112); (W, W + 2^wbits)] m2 m6)
        by (eapply munch_trans; [exact MUF4| eapply munch_weaken; [| exact MU6]; subfp]).
      pose proof (wmono_trans psegsS _ _ _ WMA4 WM6) as WMA6. pose proof (wmono_trans psegsS _ _ _ WMF4 WM6) as WMF6.
      clear MUA4 MUF4 MUH4 WMA4 WMF4.
      match type of MU6 with munch _ ?m0x _ => xport_all m0x m6 MU6 WM6 end. clear MU6 WM6.
      pose proof (munch_refl [(NS, NS + 168); (dst, dst + 112)] m6) as MUW. pose proof (wmono_refl psegsS m6) as WMW.
       
      zstep. zstep. zstep. zstep. zstep.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (N_B5 : rw_cells psegsS mm (NS + 168) [CB 7008 b5])
          by (eapply (rw_cells_transport_n _ _ _ _ _ 7008); [reflexivity| exact N_B5h| exact MUF6| exact WMF6| cbn [disjoint_from]; lia]);
        assert (WCE : rw_cells psegsS mm W [CB (Z.to_nat (2^wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody)])
          by (eapply rw_cells_transport_n; [apply cb_size; lia| exact WC6h| exact MUW| exact WMW| cbn [disjoint_from]; lia])
      end.
      eapply K.
      + unfold WALL. rewrite WL. exact MUA6.
      + exact WMA6.
      + exact MI6.
      + apply is_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + apply zs_cells_split. repeat match goal with |- _ /\ _ => split end; assumption.
      + intros _. exact WCE.
  Qed.
End T.
