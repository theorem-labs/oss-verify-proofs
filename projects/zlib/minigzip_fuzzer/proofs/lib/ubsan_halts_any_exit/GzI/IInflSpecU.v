(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of IInflSpecP.v (md5 f8ef8594), made by
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio): GzR/MgU.GzR.GzReadCallsG.inflate_specN at gzio's plain instance
   (inflate_spec_U), from the J6P walk (ICall6.inflate_fl_R / inflate_fl_W, ICall6B.inflate_fl_inb,
   ICallN6.inflate_fl_denied), gzio's zcalloc (GzIL/ZcallU), malloc's and the fresh-bytes contracts, and the
   model posts of GzI/IInflPostU. Stages A / B / W / G / D are the walk pieces; case_R_call, case_W_call,
   case_G_rest and case_D_rest the four exits; inflate_call_U the whole call. NEW. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require ImageU.   (* pc-inflate U5: the usegs restatement *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvCall InflateInvC InflateInvW InflateCall InflateIeq
  InflateIeqApi InflateIeqHarness InflateSmodR InflatePostR InflateResultR InflateWinLenR InflateDtOblivP InflatePadOk
  InflateCarInflate InflateLxsFrame InflateCarDef.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require FlGen6u FlInf6u InflRod6 ICall6 InflCtx6 Callee6c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require CalleeAny6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Callee6u CalleeKits6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IInstRU IRealS IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import InflEnvFU InflPreU TwinC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require TwinA LxsP InflPostU LnRunG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Exec SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require RodU MemRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzIL Require PostG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInflPostU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInv InflateWinLenSR InflateWinBlkR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require TwinB ZcallU LnRun InflPostWU DenLinkU.   (* pc-inflate U5: DenLinkU = DenLinkP at J6U *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealSPost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require ICall6B ICallN6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require CatSim.
(* as GzI/IInflPostU: the plain twin's closure carries Spec/MallocCtrl's `Global Set Keyed Unification`; Local here *)
Local Set Keyed Unification.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac kin := unfold FlGen6u.FL_KEEP; cbn [In]; repeat (first [left; reflexivity | right]).

Section R.
Context {St ptr Cl DS : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x62000.
Hypothesis L_al : law_owned_align addr env.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).

(** stage A: the state facts *)
Lemma stageA : forall (O : list (ptr * Z)) S ni (i : istate ptr) (m : mem) c st sp tp lo (inb : list Z),
  env c st m (O ++ iblocks i) sp tp lo ->
  zriUI addr m S i ->
  owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)] ->
  exists t, InflateIeq.SEQ (ii_x i) t
    /\ srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S (ii_z i) t (addr (ii_s i)) (win_addr_u addr i)
    /\ InflateInvC.UIc t /\ InflateInvW.WCL t /\ FlInf6u.LXS4 t
    /\ 16 <= ni.
Proof.
  intros O S ni i m c st sp tp lo inb ENV (ZR & WN0 & _) INO.
  unfold zriSU, srepS in ZR. destruct ZR as ((UI & WC & B39 & LX) & t & SQ & SAt).
  exists t. split; [exact SQ|]. split; [exact SAt|].
  pose proof SAt as (_ & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & _).
  pose proof SQ as (EC & _).
  assert (Hs0 : is_head (ii_x i) = 0).
  { unfold InflateIeq.icoreq in EC. injection EC as _ _ _ _ _ _ _ EHD _. congruence. }
  split; [exact (UIc_SEQ (ii_x i) t (UIc_of_UI _ UI B39) SQ RG Hs0)|].
  split; [exact (WCL_SEQ (ii_x i) t WC SQ)|].
  assert (NSs : is_mode (ii_x i) <> SYNC) by (rewrite <- (InflateIeqApi.SEQ_mode _ _ SQ); exact NS).
  split.
  { apply (LXS4_SEQ (ii_x i) t); [exact (GzIL.LxsP.lxs4_of_lxsw _ LX NSs)| first [exact EC | exact (eq_sym EC)]]. }
  destruct (owned_iv_facts addr env L_heap L_img L_al L_pos _ _ _ _ _ _ _ _ _ ENV INO) as (lo' & hi' & _ & L1 & _ & L3 & _).
  lia.
Qed.

(** stage B: the walk at gzio's facts (current ICall6: SP47 / IC / the pad as premises here) *)
(* P4c/P5 (pc-inflate U5, TL 01:59Z): the six model statements of J6U's ICall6 are named premises (U6's boundary
   list); LOOP6 / MEMCPY6 / ADLER6 / CRC6 are discharged inside J6U and drop. *)
Hypothesis FFOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt.
Hypothesis FASTOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt.
Hypothesis CLPINVc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
Hypothesis CBC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Hypothesis LL1C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
Hypothesis LL2C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt.
Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
Hypothesis ENTRYC : InflCallC.entryc_stmt.
Hypothesis PADC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt.
Hypothesis RCC : InflCallC.rcc_stmt.
Hypothesis POSTC : InflCallC.postc_stmt.
Hypothesis ASKWB : InflWb0.askwb_stmt.

Lemma stageB : forall (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m : mem) S As W ni no lo (t : inflate_state) (z : zstrm) (inb w : list Z) (jdt : list byte),
  let regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  let zc2 := mkZCall (map (fun v => v mod 256) inb) (zlen w) (InflateIeqApi.zs_with_dt z (dt_of jdt)) in
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As W ->
  InflateInvC.UIc t -> InflateInvW.WCL t -> FlInf6u.LXS4 t ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m S ni (zlen inb) no (zlen w) z As AddrU.f_zcalloc AddrU.f_zcfree ->
  MemRel.cell DUImg.psegs m (S + 88) 4 (dt_of jdt) -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31 ->
  -1 <= zs_msg z <= 27 -> 0 <= zs_adler z < 2 ^ 64 ->
  0 <= zs_total_in z < 2 ^ 64 -> 0 <= zs_total_out z < 2 ^ 64 ->
  bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) -> stk DUImg.psegs m lo (bv_unsigned sp) ->
  wr_at DUImg.psegs m S 48 ->
  (* placement *)
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  0x62000 <= lo -> lo + 1024 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
  16 <= ni -> ni + zlen inb <= lo ->
  0 < no -> no + zlen w < 2 ^ 63 -> (no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  (bv_unsigned sp <= no \/ no + zlen w <= lo) ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (* the stream, the block and the window apart from the output and the input *)
  (no + zlen w <= S \/ S + 112 <= no) -> (no + zlen w <= As \/ As + 7176 <= no) ->
  (W <> 0 -> no + zlen w <= W \/ W + 2 ^ is_wbits t <= no) ->
  (ni + zlen inb <= S \/ S + 112 <= ni) -> (ni + zlen inb <= As \/ As + 7176 <= ni) ->
  (W <> 0 -> ni + zlen inb <= W \/ W + 2 ^ is_wbits t <= ni) ->
  S + 112 <= lo -> As mod 16 = 0 -> As + 7176 <= lo -> (W <> 0 -> W mod 16 = 0 /\ W + 2 ^ is_wbits t <= lo) ->
  (ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) ->
  bv_unsigned sp <= 2 ^ 47 -> InflRod6.rod6_clear m -> InflateInv.binv_saved t ->
  snd (inflate_p ivar_ref None t zc2 Z_NO_FLUSH) = None ->
  exists (R' : bvmap 5 word) (m' : mem) (nout : Z),
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec.msteps DUImg.psegs
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz MgU.GzR.GzReadCallsG.GZC_INFLATE) fc None m (seg_rom DUImg.psegs))
      (MS (mkR ra sp gp tp (Sem.reg_get R' 5) (Sem.reg_get R' 6) (Sem.reg_get R' 7) s0 s1 (Sem.reg_get R' 10) (Sem.reg_get R' 11)
               (Sem.reg_get R' 12) (Sem.reg_get R' 13) (Sem.reg_get R' 14) (Sem.reg_get R' 15) (Sem.reg_get R' 16) (Sem.reg_get R' 17)
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Sem.reg_get R' 28) (Sem.reg_get R' 29) (Sem.reg_get R' 30) (Sem.reg_get R' 31))
          F (ret_pc ra) fc None m' (seg_rom DUImg.psegs))
    /\ Sem.reg_get R' 10 = wz (zr_rc (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))))
    /\ 0 <= nout <= zlen w
    /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.frame_mod m m'
         ((wz (bv_unsigned sp - FlInf6u.FL_IFR), FlInf6u.FL_IFR) :: (wz S, 112) :: (wz no, nout)
          :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t)))
    /\ nout = zlength (zr_output (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))))
    /\ - 4 <= zr_consumed (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))) <= zlen inb
    /\ FlInf6u.FL_IREP m' (FlGen6u.IP S As W) (fst (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH)))
    /\ FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))))
         (zlen inb - zr_consumed (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH)))) (no + nout) (zlen w - nout)
         (zr_strm (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH)))) As AddrU.f_zcalloc AddrU.f_zcfree
    /\ ExSmallIface.holds DUImg.psegs m' no (zr_output (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))))
    /\ (W = 0 <-> is_window_blk (fst (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))) = None)
    /\ MemRel.cell DUImg.psegs m' (S + 88) 4 (zs_data_type (zr_strm (snd (fst (inflate_p ivar_ref None t zc2 Z_NO_FLUSH))))).
Proof.
  intros F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m S As W ni no lo t z
         inb w jdt regs zc2 SAt UT WT LT IZ ZDT DTR MSGR ADL TIN TOUT SRC WIN STK WZH HW HN LO0 LOSP SP16 NI16 NIB
         NO0 NOB NOI NOSP NIO SNO ANO WNO SNI ANI WNI SLO A16 ALO WLO NII SP47T ICT BSV HA.
  pose proof SAt as (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG & WR & APs & IV).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  destruct WR as (WRs & WRw & WRp).
  unfold IS_SIZE_S in *. change ISLayout.isl_SIZE with 7176 in *. unfold placedU, IMG_LO_U, IMG_HI_U in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. pose proof (bv_unsigned_in_range 64 ra) as RRA.
  unfold bv_modulus in RSP, RRA. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP, RRA.
  assert (LNI : zlength (zc_input zc2) = zlen inb) by (unfold zc2, zlength, zlen; cbn [zc_input]; rewrite length_map; reflexivity).
  assert (LNO : zc_avail_out zc2 = zlen w) by reflexivity.
  assert (HWL : W <> 0 -> arr_len (is_window t) = 2 ^ is_wbits t /\ 0 < W /\ (W + arr_len (is_window t) <= 0x10000 \/ 0x62000 <= W)
                          /\ W + arr_len (is_window t) <= 2 ^ 47 /\ 0 <= is_wbits t <= 23).
  { intros HW0. destruct (WI HW0) as (Wb & WL & (Wp0 & Wpi) & W47).
    split; [exact WL|]. split; [exact Wp0|]. split; [exact Wpi|]. split; [exact W47| exact Wb]. }
  (* the registers *)
  assert (G10 : getr regs 10 = SymEx2Expr.zw (FlGen6u.ip_strm (FlGen6u.IP S As W))) by reflexivity.
  assert (G11 : getr regs 11 = SymEx2Expr.zw Z_NO_FLUSH) by reflexivity.
  assert (G2 : getr regs 2 = SymEx2Expr.zw (bv_unsigned sp)).
  { transitivity sp; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (G1 : getr regs 1 = SymEx2Expr.zw (bv_unsigned ra)).
  { transitivity ra; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  (* the blocks *)
  assert (BOK : FlGen6u.blocks_ok m lo (FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t))).
  { unfold FlGen6u.blocks_ok, FlGen6u.iblocks. cbn [FlGen6u.ip_p FlGen6u.ip_w].
    apply Forall_cons.
    - cbn [fst snd]. unfold ExSmallIface.blk_okz, FlGen6u.FL_ISTATE_N, FlGen6u.FL_IMG_TOP.
      destruct PS as (PS0 & PSi).
      refine (conj A16 (conj PS0 (conj ALO (conj PSi _)))). exact (pre_sok m As 7176 WRs ltac:(clear; lia)).
    - destruct (Z.eqb_spec W 0) as [W0|W0]; [apply Forall_nil|]. apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. destruct (HWL W0) as (WL & Wp0 & Wpi & W47 & Wb). destruct (WLO W0) as (W16 & WL2).
      unfold ExSmallIface.blk_okz, FlGen6u.FL_IMG_TOP. rewrite <- WL.
      split; [exact W16|]. split; [exact Wp0|]. split; [rewrite WL; exact WL2|]. split; [exact Wpi|].
      exact (pre_sok m W _ (WRw W0) ltac:(rewrite WL; apply Z.pow_nonneg; clear; lia)). }
  (* writable memory *)
  assert (SOKf : store_ok DUImg.psegs m (Z_to_bv 64 (bv_unsigned sp - FlGen6u.FL_FRA)) (Z.to_nat FlGen6u.FL_FRA) = true).
  { unfold FlGen6u.FL_FRA. apply pre_sok; [| clear; lia].
    apply (wr_of_stk m lo (bv_unsigned sp)); [exact STK| clear - LOSP; lia| clear; lia| clear; lia]. }
  assert (SOKz : store_ok DUImg.psegs m (Z_to_bv 64 S) 112%nat = true).
  { change 112%nat with (Z.to_nat 112). apply pre_sok; [| clear; lia].
    destruct WZH as (Z0 & Z1 & ZW). destruct WRp as (P0' & P1' & PW).
    split; [exact Z0|]. split; [clear - P1'; lia|]. intros k Hk.
    destruct (Z_lt_le_dec k 48) as [K|K]; [apply ZW; clear - K Hk; lia|].
    replace (S + k) with (S + 48 + (k - 48)) by (clear; lia). apply PW. clear - K Hk; lia. }
  assert (SOKo : store_ok DUImg.psegs m (Z_to_bv 64 no) (Z.to_nat (zc_avail_out zc2)) = true).
  { rewrite LNO. apply pre_sok; [| clear - HW; lia]. destruct WIN as [_ WR0].
    unfold gz_bytes in WR0. rewrite length_map in WR0. exact WR0. }
  (* apartness: the frame, the stream, the output, the padded input, the block, the window *)
  assert (L0 : 0 <= zlen inb) by (unfold zlen; clear; lia).
  set (sp_ := bv_unsigned sp) in *.
  pose proof APs as (APSA & APW). destruct PS as (PS0 & PSi).
  unfold IS_SIZE_S in APSA, APW. change ISLayout.isl_SIZE with 7176 in APSA, APW.
  assert (AP : ExSmallIface.all_apart ((sp_ - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (FlGen6u.ip_strm (FlGen6u.IP S As W), 112)
                 :: (no, zc_avail_out zc2) :: (ni, zlength (zc_input zc2))
                 :: FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t))).
  { assert (EIB : FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t)
                  = (As, 7176) :: (if W =? 0 then [] else [(W, 2 ^ is_wbits t)])) by reflexivity.
    assert (EST : FlGen6u.ip_strm (FlGen6u.IP S As W) = S) by reflexivity.
    rewrite LNO, LNI, EIB, EST. unfold FlGen6u.FL_FRA.
    destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all].
    - repeat split; unfold ExSmallIface.apart in *.
      + clear - SLO LOSP; lia.
      + clear - NOSP LOSP; lia.
      + clear - NIB LOSP; lia.
      + clear - ALO LOSP; lia.
      + clear - SNO; lia.
      + clear - SNI; lia.
      + exact APSA.
      + clear - NIO; lia.
      + clear - ANO; lia.
      + clear - ANI; lia.
    - destruct (HWL W0) as (WL & Wp0 & Wpi & W47 & Wb). destruct (WLO W0) as (W16 & WL2).
      destruct (APW W0) as (AW1 & AW2). rewrite WL in AW1, AW2.
      assert (WP : 0 < 2 ^ is_wbits t) by (apply Z.pow_pos_nonneg; clear - Wb; lia).
      pose proof (WNO W0) as WNO'. pose proof (WNI W0) as WNI'.
      repeat split; unfold ExSmallIface.apart in *.
      + clear - SLO LOSP; lia.
      + clear - NOSP LOSP; lia.
      + clear - NIB LOSP; lia.
      + clear - ALO LOSP; lia.
      + clear - WL2 LOSP; lia.
      + clear - SNO; lia.
      + clear - SNI; lia.
      + exact APSA.
      + first [exact AW1 | clear - AW1; lia].
      + clear - NIO; lia.
      + clear - ANO; lia.
      + clear - WNO'; lia.
      + clear - ANI; lia.
      + clear - WNI'; lia.
      + first [exact AW2 | clear - AW2; lia]. }
  (* off the image *)
  assert (IMG : forall a k, In (a, k) [(sp_ - FlGen6u.FL_FRA, FlGen6u.FL_FRA); (FlGen6u.ip_strm (FlGen6u.IP S As W), 112);
                                       (no, zc_avail_out zc2); (ni, zlength (zc_input zc2))] ->
                       a + k <= FlGen6u.FL_RO_LO \/ FlGen6u.FL_IMG_TOP <= a).
  { rewrite LNO, LNI. unfold FlGen6u.FL_FRA, FlGen6u.FL_RO_LO, FlGen6u.FL_IMG_TOP. cbn [FlGen6u.ip_strm].
    intros a k Hin. cbn [In] in Hin.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-.
    - clear - LO0 LOSP; lia.
    - destruct PP as (_ & PPi). exact PPi.
    - exact NOI.
    - exact NII. }
  assert (BI : ni + zlength (zc_input zc2) < 2 ^ 63) by (rewrite LNI; clear - NIB LOSP RSP SP47T; lia).
  assert (BO : no + zc_avail_out zc2 < 2 ^ 63) by (rewrite LNO; exact NOB).
  assert (NO31 : zc_avail_out zc2 < 2 ^ 31) by (rewrite LNO; clear - HW; lia).
  assert (N31 : zlength (zc_input zc2) + InflInvC.IPAD < 2 ^ 31) by (rewrite LNI; exact HN).
  (* the state, the input, the z_stream *)
  pose proof (pre_irep m S z t As W SAt) as IR.
  pose proof (pre_holds m ni inb SRC) as HLD.
  assert (ZS : FlGen6u.izs_cells FlInf6u.FL_MSGA m (FlGen6u.ip_strm (FlGen6u.IP S As W)) ni (zlength (zc_input zc2)) no
                 (zc_avail_out zc2) (zc_strm zc2) (FlGen6u.ip_p (FlGen6u.IP S As W)) AddrU.f_zcalloc AddrU.f_zcfree).
  { rewrite LNI, LNO. cbn [FlGen6u.ip_strm FlGen6u.ip_p].
    apply (GzIL.InflPostU.izs_cells_eq m S ni (zlen inb) no (zlen w) z); [reflexivity..| exact IZ]. }
  assert (ZDT' : MemRel.cell DUImg.psegs m (FlGen6u.ip_strm (FlGen6u.IP S As W) + 88) 4 (zs_data_type (zc_strm zc2))).
  { unfold zc2; cbn [zc_strm InflateIeqApi.zs_with_dt zs_data_type FlGen6u.ip_strm]; exact ZDT. }
  assert (FA : 0 < AddrU.f_zcalloc < 2 ^ 64) by (clear; lia).
  assert (FF : 0 < AddrU.f_zcfree < 2 ^ 64) by (clear; lia).
  assert (SAFE : FlInf6u.FL_ISAFE t zc2 Z_NO_FLUSH).
  { unfold FlInf6u.FL_ISAFE. split; [exact UT|]. split.
    - unfold InflateInvCall.zcall_ok. rewrite LNI, LNO.
      unfold zc2. cbn [zc_input zc_strm InflateIeqApi.zs_with_dt zs_total_in zs_total_out zs_adler zs_data_type].
      split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
      split; [clear - HN; lia|].
      split; [clear - HW; lia|]. split; [exact TIN|]. split; [exact TOUT|]. split; [exact ADL| exact DTR].
    - split; [exact LT|]. split; [exact MSGR| unfold Z_NO_FLUSH; clear; lia]. }
  pose proof (ICall6.inflate_fl_R (fx := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.mkFP F fc) FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                regs m (FlGen6u.IP S As W) t zc2 Z_NO_FLUSH sp_ (bv_unsigned ra) ni no lo AddrU.f_zcalloc AddrU.f_zcfree
                G10 G11 G2 G1 RRA SP16
                ltac:(unfold FlGen6u.FL_FRA; clear - LOSP; lia) SP47T ltac:(unfold FlGen6u.FL_IMG_TOP; exact LO0)
                BOK ICT (proj1 PP) P47 P8 ltac:(clear - NI16; lia) NO0 SOKf SOKz SOKo AP IMG BI BO NO31 N31 IR WB HLD
                BSV ZS ZDT' FA FF SAFE WT None HA) as FLR.
  cbv zeta in FLR.
  destruct FLR as (R' & m' & nout & NOUT & FMOD & RUN & A10 & A2 & A1 & KP & (EN & CONS & IR' & ZS' & HLD' & WB' & DT')).
  assert (KG : forall r, In r FlGen6u.FL_KEEP -> Sem.reg_get R' r = Sem.reg_get regs r).
  { intros r Hr. pose proof (KP r Hr) as E. unfold FlGen6u.FL_KEEP in Hr. cbn [In] in Hr.
    repeat (destruct Hr as [<-|Hr]; [exact E|]). destruct Hr. }
  pose proof (GzIL.LnRunG.line_run_gz DUImg.psegs F fc ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ _ m m' _ R' RUN
                (eq_trans A1 (Z_to_bv_bv_unsigned ra)) (eq_trans A2 (Z_to_bv_bv_unsigned sp))
                (KG 3%bv ltac:(kin)) (KG 4%bv ltac:(kin)) (KG 8%bv ltac:(kin)) (KG 9%bv ltac:(kin))
                (KG 18%bv ltac:(kin)) (KG 19%bv ltac:(kin)) (KG 20%bv ltac:(kin)) (KG 21%bv ltac:(kin)) (KG 22%bv ltac:(kin))
                (KG 23%bv ltac:(kin)) (KG 24%bv ltac:(kin)) (KG 25%bv ltac:(kin)) (KG 26%bv ltac:(kin)) (KG 27%bv ltac:(kin)))
    as LR.
  rewrite LNI in CONS, ZS'.
  exists R', m', nout.
  split; [rewrite GzIL.LnRunG.ret_pc_land; exact LR|].
  split; [exact A10|].
  split; [exact NOUT|].
  split; [exact FMOD|].
  split; [exact EN|]. split; [exact CONS|]. split; [exact IR'|]. split; [exact ZS'|].
  split; [exact HLD'|]. split; [exact WB'| exact DT'].
Qed.

(** stage W: the window walk to updatewindow's zalloc, then gzio's zcalloc to malloc *)
Lemma stageW : forall (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m : mem) S As W ni no lo (t : inflate_state) (z : zstrm) (inb w : list Z) (jdt : list byte) (sz : Z),
  let regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  let zc2 := mkZCall (map (fun v => v mod 256) inb) (zlen w) (InflateIeqApi.zs_with_dt z (dt_of jdt)) in
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As W ->
  InflateInvC.UIc t -> InflateInvW.WCL t -> FlInf6u.LXS4 t ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m S ni (zlen inb) no (zlen w) z As AddrU.f_zcalloc AddrU.f_zcfree ->
  MemRel.cell DUImg.psegs m (S + 88) 4 (dt_of jdt) -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31 ->
  -1 <= zs_msg z <= 27 -> 0 <= zs_adler z < 2 ^ 64 ->
  0 <= zs_total_in z < 2 ^ 64 -> 0 <= zs_total_out z < 2 ^ 64 ->
  bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) -> stk DUImg.psegs m lo (bv_unsigned sp) ->
  wr_at DUImg.psegs m S 48 ->
  (* placement *)
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  0x62000 <= lo -> lo + 1024 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
  16 <= ni -> ni + zlen inb <= lo ->
  0 < no -> no + zlen w < 2 ^ 63 -> (no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  (bv_unsigned sp <= no \/ no + zlen w <= lo) ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (* the stream, the block and the window apart from the output and the input *)
  (no + zlen w <= S \/ S + 112 <= no) -> (no + zlen w <= As \/ As + 7176 <= no) ->
  (W <> 0 -> no + zlen w <= W \/ W + 2 ^ is_wbits t <= no) ->
  (ni + zlen inb <= S \/ S + 112 <= ni) -> (ni + zlen inb <= As \/ As + 7176 <= ni) ->
  (W <> 0 -> ni + zlen inb <= W \/ W + 2 ^ is_wbits t <= ni) ->
  S + 112 <= lo -> As mod 16 = 0 -> As + 7176 <= lo -> (W <> 0 -> W mod 16 = 0 /\ W + 2 ^ is_wbits t <= lo) ->
  (ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) ->
  bv_unsigned sp <= 2 ^ 47 -> InflRod6.rod6_clear m -> InflateInv.binv_saved t ->
  snd (inflate_p ivar_ref None t zc2 Z_NO_FLUSH) = Some sz ->
  exists (R1 : bvmap 5 word) (m1 : mem) (nout : Z) (RW : bvmap 5 word),
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec.msteps DUImg.psegs
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz MgU.GzR.GzReadCallsG.GZC_INFLATE) fc None m (seg_rom DUImg.psegs))
      (MS R1 F (wz (MgU.Gz.GzPcU.gzio_callee_pc_u CMalloc)) fc None m1 (seg_rom DUImg.psegs))
    /\ Sem.reg_get R1 10 = wz sz /\ Sem.reg_get R1 1 = wz FlInf6u.FL_A_ZB
    /\ Sem.reg_get R1 2 = wz (bv_unsigned sp - FlInf6u.FL_ZWD) /\ Sem.reg_get R1 3 = gp /\ Sem.reg_get R1 4 = tp
    /\ (forall rg, In rg FlGen6u.FL_KEEP -> Sem.reg_get R1 rg = Sem.reg_get RW rg)
    /\ 0 <= nout <= zlen w
    /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.frame_mod m m1
         ((wz (bv_unsigned sp - FlInf6u.FL_IFR), FlInf6u.FL_IFR) :: (wz S, 112) :: (wz no, nout)
          :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t)))
    /\ W = 0
    /\ ICall6.TWF regs RW (FlGen6u.IP S As W) ni no t zc2 Z_NO_FLUSH AddrU.f_zcalloc AddrU.f_zcfree sz m1
    /\ (exists sx cx rx, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.inf_loop ivar_ref Z_NO_FLUSH (InflateInvApi.W1M t (icall_of_zcall zc2)) = (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.SLeave, mkW sx cx rx)
                         /\ ir_put rx = nout).
Proof.
  intros F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m S As W ni no lo t z
         inb w jdt sz regs zc2 SAt UT WT LT IZ ZDT DTR MSGR ADL TIN TOUT SRC WIN STK WZH HW HN LO0 LOSP SP16 NI16 NIB
         NO0 NOB NOI NOSP NIO SNO ANO WNO SNI ANI WNI SLO A16 ALO WLO NII SP47T ICT BSV HA.
  pose proof SAt as (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG & WR & APs & IV).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  destruct WR as (WRs & WRw & WRp).
  unfold IS_SIZE_S in *. change ISLayout.isl_SIZE with 7176 in *. unfold placedU, IMG_LO_U, IMG_HI_U in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. pose proof (bv_unsigned_in_range 64 ra) as RRA.
  unfold bv_modulus in RSP, RRA. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP, RRA.
  assert (LNI : zlength (zc_input zc2) = zlen inb) by (unfold zc2, zlength, zlen; cbn [zc_input]; rewrite length_map; reflexivity).
  assert (LNO : zc_avail_out zc2 = zlen w) by reflexivity.
  assert (HWL : W <> 0 -> arr_len (is_window t) = 2 ^ is_wbits t /\ 0 < W /\ (W + arr_len (is_window t) <= 0x10000 \/ 0x62000 <= W)
                          /\ W + arr_len (is_window t) <= 2 ^ 47 /\ 0 <= is_wbits t <= 23).
  { intros HW0. destruct (WI HW0) as (Wb & WL & (Wp0 & Wpi) & W47).
    split; [exact WL|]. split; [exact Wp0|]. split; [exact Wpi|]. split; [exact W47| exact Wb]. }
  (* the registers *)
  assert (G10 : getr regs 10 = SymEx2Expr.zw (FlGen6u.ip_strm (FlGen6u.IP S As W))) by reflexivity.
  assert (G11 : getr regs 11 = SymEx2Expr.zw Z_NO_FLUSH) by reflexivity.
  assert (G2 : getr regs 2 = SymEx2Expr.zw (bv_unsigned sp)).
  { transitivity sp; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (G1 : getr regs 1 = SymEx2Expr.zw (bv_unsigned ra)).
  { transitivity ra; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  (* the blocks *)
  assert (BOK : FlGen6u.blocks_ok m lo (FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t))).
  { unfold FlGen6u.blocks_ok, FlGen6u.iblocks. cbn [FlGen6u.ip_p FlGen6u.ip_w].
    apply Forall_cons.
    - cbn [fst snd]. unfold ExSmallIface.blk_okz, FlGen6u.FL_ISTATE_N, FlGen6u.FL_IMG_TOP.
      destruct PS as (PS0 & PSi).
      refine (conj A16 (conj PS0 (conj ALO (conj PSi _)))). exact (pre_sok m As 7176 WRs ltac:(clear; lia)).
    - destruct (Z.eqb_spec W 0) as [W0|W0]; [apply Forall_nil|]. apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. destruct (HWL W0) as (WL & Wp0 & Wpi & W47 & Wb). destruct (WLO W0) as (W16 & WL2).
      unfold ExSmallIface.blk_okz, FlGen6u.FL_IMG_TOP. rewrite <- WL.
      split; [exact W16|]. split; [exact Wp0|]. split; [rewrite WL; exact WL2|]. split; [exact Wpi|].
      exact (pre_sok m W _ (WRw W0) ltac:(rewrite WL; apply Z.pow_nonneg; clear; lia)). }
  (* writable memory *)
  assert (SOKf : store_ok DUImg.psegs m (Z_to_bv 64 (bv_unsigned sp - FlGen6u.FL_FRA)) (Z.to_nat FlGen6u.FL_FRA) = true).
  { unfold FlGen6u.FL_FRA. apply pre_sok; [| clear; lia].
    apply (wr_of_stk m lo (bv_unsigned sp)); [exact STK| clear - LOSP; lia| clear; lia| clear; lia]. }
  assert (SOKz : store_ok DUImg.psegs m (Z_to_bv 64 S) 112%nat = true).
  { change 112%nat with (Z.to_nat 112). apply pre_sok; [| clear; lia].
    destruct WZH as (Z0 & Z1 & ZW). destruct WRp as (P0' & P1' & PW).
    split; [exact Z0|]. split; [clear - P1'; lia|]. intros k Hk.
    destruct (Z_lt_le_dec k 48) as [K|K]; [apply ZW; clear - K Hk; lia|].
    replace (S + k) with (S + 48 + (k - 48)) by (clear; lia). apply PW. clear - K Hk; lia. }
  assert (SOKo : store_ok DUImg.psegs m (Z_to_bv 64 no) (Z.to_nat (zc_avail_out zc2)) = true).
  { rewrite LNO. apply pre_sok; [| clear - HW; lia]. destruct WIN as [_ WR0].
    unfold gz_bytes in WR0. rewrite length_map in WR0. exact WR0. }
  (* apartness: the frame, the stream, the output, the padded input, the block, the window *)
  assert (L0 : 0 <= zlen inb) by (unfold zlen; clear; lia).
  set (sp_ := bv_unsigned sp) in *.
  pose proof APs as (APSA & APW). destruct PS as (PS0 & PSi).
  unfold IS_SIZE_S in APSA, APW. change ISLayout.isl_SIZE with 7176 in APSA, APW.
  assert (AP : ExSmallIface.all_apart ((sp_ - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (FlGen6u.ip_strm (FlGen6u.IP S As W), 112)
                 :: (no, zc_avail_out zc2) :: (ni, zlength (zc_input zc2))
                 :: FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t))).
  { assert (EIB : FlGen6u.iblocks (FlGen6u.IP S As W) (2 ^ is_wbits t)
                  = (As, 7176) :: (if W =? 0 then [] else [(W, 2 ^ is_wbits t)])) by reflexivity.
    assert (EST : FlGen6u.ip_strm (FlGen6u.IP S As W) = S) by reflexivity.
    rewrite LNO, LNI, EIB, EST. unfold FlGen6u.FL_FRA.
    destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all].
    - repeat split; unfold ExSmallIface.apart in *.
      + clear - SLO LOSP; lia.
      + clear - NOSP LOSP; lia.
      + clear - NIB LOSP; lia.
      + clear - ALO LOSP; lia.
      + clear - SNO; lia.
      + clear - SNI; lia.
      + exact APSA.
      + clear - NIO; lia.
      + clear - ANO; lia.
      + clear - ANI; lia.
    - destruct (HWL W0) as (WL & Wp0 & Wpi & W47 & Wb). destruct (WLO W0) as (W16 & WL2).
      destruct (APW W0) as (AW1 & AW2). rewrite WL in AW1, AW2.
      assert (WP : 0 < 2 ^ is_wbits t) by (apply Z.pow_pos_nonneg; clear - Wb; lia).
      pose proof (WNO W0) as WNO'. pose proof (WNI W0) as WNI'.
      repeat split; unfold ExSmallIface.apart in *.
      + clear - SLO LOSP; lia.
      + clear - NOSP LOSP; lia.
      + clear - NIB LOSP; lia.
      + clear - ALO LOSP; lia.
      + clear - WL2 LOSP; lia.
      + clear - SNO; lia.
      + clear - SNI; lia.
      + exact APSA.
      + first [exact AW1 | clear - AW1; lia].
      + clear - NIO; lia.
      + clear - ANO; lia.
      + clear - WNO'; lia.
      + clear - ANI; lia.
      + clear - WNI'; lia.
      + first [exact AW2 | clear - AW2; lia]. }
  (* off the image *)
  assert (IMG : forall a k, In (a, k) [(sp_ - FlGen6u.FL_FRA, FlGen6u.FL_FRA); (FlGen6u.ip_strm (FlGen6u.IP S As W), 112);
                                       (no, zc_avail_out zc2); (ni, zlength (zc_input zc2))] ->
                       a + k <= FlGen6u.FL_RO_LO \/ FlGen6u.FL_IMG_TOP <= a).
  { rewrite LNO, LNI. unfold FlGen6u.FL_FRA, FlGen6u.FL_RO_LO, FlGen6u.FL_IMG_TOP. cbn [FlGen6u.ip_strm].
    intros a k Hin. cbn [In] in Hin.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-.
    - clear - LO0 LOSP; lia.
    - destruct PP as (_ & PPi). exact PPi.
    - exact NOI.
    - exact NII. }
  assert (BI : ni + zlength (zc_input zc2) < 2 ^ 63) by (rewrite LNI; clear - NIB LOSP RSP SP47T; lia).
  assert (BO : no + zc_avail_out zc2 < 2 ^ 63) by (rewrite LNO; exact NOB).
  assert (NO31 : zc_avail_out zc2 < 2 ^ 31) by (rewrite LNO; clear - HW; lia).
  assert (N31 : zlength (zc_input zc2) + InflInvC.IPAD < 2 ^ 31) by (rewrite LNI; exact HN).
  (* the state, the input, the z_stream *)
  pose proof (pre_irep m S z t As W SAt) as IR.
  pose proof (pre_holds m ni inb SRC) as HLD.
  assert (ZS : FlGen6u.izs_cells FlInf6u.FL_MSGA m (FlGen6u.ip_strm (FlGen6u.IP S As W)) ni (zlength (zc_input zc2)) no
                 (zc_avail_out zc2) (zc_strm zc2) (FlGen6u.ip_p (FlGen6u.IP S As W)) AddrU.f_zcalloc AddrU.f_zcfree).
  { rewrite LNI, LNO. cbn [FlGen6u.ip_strm FlGen6u.ip_p].
    apply (GzIL.InflPostU.izs_cells_eq m S ni (zlen inb) no (zlen w) z); [reflexivity..| exact IZ]. }
  assert (ZDT' : MemRel.cell DUImg.psegs m (FlGen6u.ip_strm (FlGen6u.IP S As W) + 88) 4 (zs_data_type (zc_strm zc2))).
  { unfold zc2; cbn [zc_strm InflateIeqApi.zs_with_dt zs_data_type FlGen6u.ip_strm]; exact ZDT. }
  assert (FA : 0 < AddrU.f_zcalloc < 2 ^ 64) by (clear; lia).
  assert (FF : 0 < AddrU.f_zcfree < 2 ^ 64) by (clear; lia).
  assert (SAFE : FlInf6u.FL_ISAFE t zc2 Z_NO_FLUSH).
  { unfold FlInf6u.FL_ISAFE. split; [exact UT|]. split.
    - unfold InflateInvCall.zcall_ok. rewrite LNI, LNO.
      unfold zc2. cbn [zc_input zc_strm InflateIeqApi.zs_with_dt zs_total_in zs_total_out zs_adler zs_data_type].
      split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
      split; [clear - HN; lia|].
      split; [clear - HW; lia|]. split; [exact TIN|]. split; [exact TOUT|]. split; [exact ADL| exact DTR].
    - split; [exact LT|]. split; [exact MSGR| unfold Z_NO_FLUSH; clear; lia]. }
  pose proof (ICall6.inflate_fl_W (fx := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.mkFP F fc) FFOKc FASTOKc CLPINVc CBC LL1C LL2C
                DISPATCH ENTRYC PADC RCC ASKWB
                regs m (FlGen6u.IP S As W) t zc2 Z_NO_FLUSH sp_ (bv_unsigned ra) ni no lo AddrU.f_zcalloc AddrU.f_zcfree
                G10 G11 G2 RRA SP16
                ltac:(unfold FlGen6u.FL_FRA; clear - LOSP; lia) SP47T ltac:(unfold FlGen6u.FL_IMG_TOP; exact LO0)
                BOK ICT (proj1 PP) P47 P8 ltac:(clear - NI16; lia) NO0 SOKf SOKz SOKo AP IMG BI BO NO31 N31 IR WB HLD
                BSV ZS ZDT' FA FF SAFE WT None sz HA) as FLW.
  destruct FLW as (RW & m1 & nout & NOUT & FMOD & (W0 & RUN & W13 & W10 & W11 & W12 & W2 & W3 & W4 & TW & NPW)).
  assert (SZR : 0 <= sz < 2 ^ 32) by exact (InflateWinLenSR.inflate_p_ask_range ivar_ref None t zc2 Z_NO_FLUSH sz HA).
  destruct (GzIL.ZcallU.zcalloc_to_malloc_u (fx := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.mkFP F fc) RW m1 sz W13 W11 W12 SZR)
    as (R1 & RUN2 & Q10 & Q1 & QK).
  pose proof (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.CatSim.msteps_trans DUImg.psegs _ _ _ RUN RUN2) as RUNA.
  exists R1, m1, nout, RW.
  split; [exact (GzIL.LnRun.msteps_line_gz _ _ _ RUNA)|].
  split; [exact Q10|]. split; [exact Q1|].
  split; [exact (eq_trans (QK 2%bv eq_refl) W2)|].
  split; [exact (eq_trans (QK 3%bv eq_refl) W3)|].
  split; [exact (eq_trans (QK 4%bv eq_refl) W4)|].
  split.
  { intros rg Hrg. unfold FlGen6u.FL_KEEP in Hrg. cbn [In] in Hrg.
    repeat (destruct Hrg as [<-|Hrg];
              [match goal with |- Sem.reg_get _ ?r = _ => exact (QK r eq_refl) end|]). destruct Hrg. }
  split; [exact NOUT|]. split; [exact FMOD|]. split; [exact W0|]. split; [exact TW| exact NPW].
Qed.

(** stage G: updatewindow's resume at FL_A_ZB with malloc's block [pw, pw + n), to inflate's return *)
Lemma stageG : forall (F2 : bvmap 5 word) (fc2 : bv 32) (R2 RW : bvmap 5 word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m2 : mem) S As ni no lo (t : inflate_state) (z : zstrm) (inb w : list Z) (jdt : list byte) (pw n : Z),
  let regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  let zc2 := mkZCall (map (fun v => v mod 256) inb) (zlen w) (InflateIeqApi.zs_with_dt z (dt_of jdt)) in
  ICall6.TWF regs RW (FlGen6u.IP S As 0) ni no t zc2 Z_NO_FLUSH AddrU.f_zcalloc AddrU.f_zcfree n m2 ->
  (forall rg, In rg FlGen6u.FL_KEEP -> Sem.reg_get R2 rg = Sem.reg_get RW rg) ->
  GzIL.RegsFull.rfull R2 ->
  Sem.reg_get R2 10 = wz pw -> Sem.reg_get R2 2 = wz (bv_unsigned sp - FlInf6u.FL_ZWD) ->
  lo + 1024 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> InflRod6.rod6_clear m2 ->
  ExSmallIface.blk_okz DUImg.psegs m2 FlGen6u.FL_IMG_TOP lo pw n ->
  ExSmallIface.all_apart [(pw, n); (bv_unsigned sp - 1024, 1024); (S, 112); (no, zlen w); (ni, zlen inb); (As, 7176)] ->
  exists (R' : bvmap 5 word) (m3 : mem) (nout : Z) (g : Z -> Z),
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec.msteps DUImg.psegs
      (MS R2 F2 (wz FlInf6u.FL_A_ZB) fc2 None m2 (seg_rom DUImg.psegs))
      (MS (mkR ra sp gp tp (Sem.reg_get R' 5) (Sem.reg_get R' 6) (Sem.reg_get R' 7) s0 s1 (Sem.reg_get R' 10) (Sem.reg_get R' 11)
               (Sem.reg_get R' 12) (Sem.reg_get R' 13) (Sem.reg_get R' 14) (Sem.reg_get R' 15) (Sem.reg_get R' 16) (Sem.reg_get R' 17)
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Sem.reg_get R' 28) (Sem.reg_get R' 29) (Sem.reg_get R' 30) (Sem.reg_get R' 31))
          F2 (ret_pc ra) fc2 None m3 (seg_rom DUImg.psegs))
    /\ Sem.reg_get R' 10 = wz (zr_rc (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))))
    /\ 0 <= nout <= zlen w
    /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.frame_mod m2 m3
         ((wz (bv_unsigned sp - FlInf6u.FL_IFR), FlInf6u.FL_IFR) :: (wz S, 112) :: (wz no, nout)
          :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As pw) n))
    /\ nout = zlength (zr_output (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))))
    /\ - 4 <= zr_consumed (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))) <= zlen inb
    /\ FlInf6u.FL_IREP m3 (FlGen6u.IP S As pw) (fst (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH)))
    /\ FlGen6u.izs_cells FlInf6u.FL_MSGA m3 S (ni + zr_consumed (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))))
         (zlen inb - zr_consumed (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH)))) (no + nout) (zlen w - nout)
         (zr_strm (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH)))) As AddrU.f_zcalloc AddrU.f_zcfree
    /\ ExSmallIface.holds DUImg.psegs m3 no (zr_output (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))))
    /\ MemRel.cell DUImg.psegs m3 (S + 88) 4
         (zs_data_type (zr_strm (snd (fst (inflate_p ivar_ref (Some (IB_WINDOW, g)) t zc2 Z_NO_FLUSH))))).
Proof.
  intros F2 fc2 R2 RW ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m2 S As ni no lo
         t z inb w jdt pw n regs zc2 HT RK RF P10 P2 LOSP SP47 IC BW AP.
  pose proof (bv_unsigned_in_range 64 ra) as RRA. unfold bv_modulus in RRA. change (2 ^ Z.of_N 64) with (2 ^ 64) in RRA.
  assert (LNI : zlength (zc_input zc2) = zlen inb) by (unfold zc2, zlength, zlen; cbn [zc_input]; rewrite length_map; reflexivity).
  assert (G2 : getr regs 2 = SymEx2Expr.zw (bv_unsigned sp)).
  { transitivity sp; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (G1 : getr regs 1 = SymEx2Expr.zw (bv_unsigned ra)).
  { transitivity ra; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (AP' : ExSmallIface.all_apart ((pw, n) :: (bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA)
                  :: (FlGen6u.ip_strm (FlGen6u.IP S As 0), 112) :: (no, zc_avail_out zc2) :: (ni, zlength (zc_input zc2))
                  :: FlGen6u.iblocks (FlGen6u.IP S As 0) (2 ^ is_wbits t))).
  { rewrite LNI. exact AP. }
  assert (RK' : FlGen6u.rkeep RW R2 FlGen6u.FL_KEEP).
  { intros rg Hrg. pose proof (RK rg Hrg) as E. unfold FlGen6u.FL_KEEP in Hrg. cbn [In] in Hrg.
    repeat (destruct Hrg as [<-|Hrg]; [exact E|]). destruct Hrg. }
  pose proof (ICall6B.inflate_fl_inb (fx := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.mkFP F2 fc2)
                regs RW R2 m2 (FlGen6u.IP S As 0) t zc2 Z_NO_FLUSH (bv_unsigned sp) (bv_unsigned ra) ni no lo
                AddrU.f_zcalloc AddrU.f_zcfree pw n IB_WINDOW
                HT RK' G2 G1 RRA P10 P2 ltac:(unfold FlGen6u.FL_FRA; exact LOSP) SP47 IC BW AP' POSTC) as FLB.
  cbv zeta in FLB.
  destruct FLB as (R' & m3 & nout & g & _ & RUN & NOUT & FMOD & A10 & A2 & A1 & KP & (EN & CONS & IR' & ZS' & HLD' & DT')).
  rewrite LNI in CONS, ZS'.
  pose proof (GzIL.LnRun.msteps_line_gz _ _ _ RUN) as RUN'.
  assert (HF : GzIL.RegsFull.rfull R') by exact (GzIL.RegsFull.msteps_full DUImg.psegs _ _ RUN' RF).
  unfold GzIL.RegsFull.rfull, GzIL.RegsFull.canon in HF.
  rewrite HF in RUN'.
  assert (E1' : Sem.reg_get R' 1 = ra) by exact (eq_trans A1 (Z_to_bv_bv_unsigned ra)).
  assert (E2' : Sem.reg_get R' 2 = sp) by exact (eq_trans A2 (Z_to_bv_bv_unsigned sp)).
  assert (KG : forall r, In r FlGen6u.FL_KEEP -> Sem.reg_get R' r = Sem.reg_get regs r).
  { intros r Hr. pose proof (KP r Hr) as E. unfold FlGen6u.FL_KEEP in Hr. cbn [In] in Hr.
    repeat (destruct Hr as [<-|Hr]; [exact E|]). destruct Hr. }
  rewrite E1', E2', (KG 3%bv ltac:(kin)), (KG 4%bv ltac:(kin)), (KG 8%bv ltac:(kin)), (KG 9%bv ltac:(kin)),
    (KG 18%bv ltac:(kin)), (KG 19%bv ltac:(kin)), (KG 20%bv ltac:(kin)), (KG 21%bv ltac:(kin)), (KG 22%bv ltac:(kin)),
    (KG 23%bv ltac:(kin)), (KG 24%bv ltac:(kin)), (KG 25%bv ltac:(kin)), (KG 26%bv ltac:(kin)), (KG 27%bv ltac:(kin)) in RUN'.
  exists R', m3, nout, g.
  split; [rewrite GzIL.LnRunG.ret_pc_land; exact RUN'|].
  split; [exact A10|]. split; [exact NOUT|]. split; [exact FMOD|].
  split; [exact EN|]. split; [exact CONS|]. split; [exact IR'|]. split; [exact ZS'|].
  split; [exact HLD'| exact DT'].
Qed.

(** stage D: updatewindow's resume at FL_A_ZB with malloc's NULL, to inflate's MEM return (IRealS.inflate_den) *)
Lemma stageD : forall (F2 : bvmap 5 word) (fc2 : bv 32) (R2 RW : bvmap 5 word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m2 : mem) S As ni no (t : inflate_state) (z : zstrm) (inb w : list Z) (jdt : list byte) (n : Z),
  let regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  let zc2 := mkZCall (map (fun v => v mod 256) inb) (zlen w) (InflateIeqApi.zs_with_dt z (dt_of jdt)) in
  ICall6.TWF regs RW (FlGen6u.IP S As 0) ni no t zc2 Z_NO_FLUSH AddrU.f_zcalloc AddrU.f_zcfree n m2 ->
  (forall rg, In rg FlGen6u.FL_KEEP -> Sem.reg_get R2 rg = Sem.reg_get RW rg) ->
  GzIL.RegsFull.rfull R2 ->
  Sem.reg_get R2 10 = wz 0 -> Sem.reg_get R2 2 = wz (bv_unsigned sp - FlInf6u.FL_ZWD) ->
  bv_unsigned sp <= 2 ^ 47 -> zlen w < 2 ^ 31 ->
  exists (R' : bvmap 5 word) (m3 : mem) (sx : inflate_state) (cx : icall) (rx : iregs),
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec.msteps DUImg.psegs
      (MS R2 F2 (wz FlInf6u.FL_A_ZB) fc2 None m2 (seg_rom DUImg.psegs))
      (MS (mkR ra sp gp tp (Sem.reg_get R' 5) (Sem.reg_get R' 6) (Sem.reg_get R' 7) s0 s1 (Sem.reg_get R' 10) (Sem.reg_get R' 11)
               (Sem.reg_get R' 12) (Sem.reg_get R' 13) (Sem.reg_get R' 14) (Sem.reg_get R' 15) (Sem.reg_get R' 16) (Sem.reg_get R' 17)
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Sem.reg_get R' 28) (Sem.reg_get R' 29) (Sem.reg_get R' 30) (Sem.reg_get R' 31))
          F2 (ret_pc ra) fc2 None m3 (seg_rom DUImg.psegs))
    /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.inf_loop ivar_ref Z_NO_FLUSH
         (InflateInvApi.W1M t (icall_of_zcall zc2)) = (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.SLeave, mkW sx cx rx)
    /\ Sem.reg_get R' 10 = wz (zr_rc (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH)))
    /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.frame_mod m2 m3 (FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As 0) (2 ^ is_wbits t)))
    /\ 0 <= ir_put rx <= zlen w /\ zlength (zr_output (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH))) = ir_put rx
    /\ - 4 <= zr_consumed (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH)) <= zlen inb
    /\ FlInf6u.FL_IREP m3 (FlGen6u.IP S As 0) (fst (inflate_den ivar_ref t zc2 Z_NO_FLUSH))
    /\ FlGen6u.izs_cells FlInf6u.FL_MSGA m3 S (ni + zr_consumed (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH)))
         (zlen inb - zr_consumed (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH))) (no + ir_put rx) (zlen w - ir_put rx)
         (zr_strm (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH))) As AddrU.f_zcalloc AddrU.f_zcfree
    /\ ExSmallIface.holds DUImg.psegs m3 no (zr_output (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH)))
    /\ MemRel.cell DUImg.psegs m3 (S + 88) 4 (zs_data_type (zr_strm (snd (inflate_den ivar_ref t zc2 Z_NO_FLUSH)))).
Proof.
  intros F2 fc2 R2 RW ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m2 S As ni no
         t z inb w jdt n regs zc2 HT RK RF P10 P2 SP47 HWB.
  pose proof (bv_unsigned_in_range 64 ra) as RRA. unfold bv_modulus in RRA. change (2 ^ Z.of_N 64) with (2 ^ 64) in RRA.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  assert (LNI : zlength (zc_input zc2) = zlen inb) by (unfold zc2, zlength, zlen; cbn [zc_input]; rewrite length_map; reflexivity).
  assert (G2 : getr regs 2 = SymEx2Expr.zw (bv_unsigned sp)).
  { transitivity sp; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (G1 : getr regs 1 = SymEx2Expr.zw (bv_unsigned ra)).
  { transitivity ra; [reflexivity|]. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (RK' : FlGen6u.rkeep RW R2 FlGen6u.FL_KEEP).
  { intros rg Hrg. pose proof (RK rg Hrg) as E. unfold FlGen6u.FL_KEEP in Hrg. cbn [In] in Hrg.
    repeat (destruct Hrg as [<-|Hrg]; [exact E|]). destruct Hrg. }
  pose proof HT as (sp0 & sx' & cx' & rx' & pd & T). cbv zeta in T.
  destruct T as (_ & Hchk & EQL' & _ & _ & _ & _ & _ & _ & _ & RIv & _).
  pose proof (ICallN6.inflate_fl_denied (fx := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.mkFP F2 fc2)
                regs RW R2 m2 (FlGen6u.IP S As 0) t zc2 Z_NO_FLUSH (bv_unsigned sp) (bv_unsigned ra) ni no
                AddrU.f_zcalloc AddrU.f_zcfree n HT RK' G2 G1 RRA P10 P2 (proj1 RSP) SP47) as FLD.
  cbv zeta in FLD.
  destruct FLD as (R' & m3 & sx & cx & rx & EQL & _ & _ & RUN & FMOD & A10 & A2 & A1 & KP & PUT & OLN & CONS & IR' & ZS'
                   & HLD' & DT').
  rewrite EQL in EQL'. injection EQL' as E1 E2 E3. subst sx' cx' rx'.
  unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateInv.RINV in RIv. cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
  destruct RIv as (_ & _ & _ & _ & Rl0 & _ & Rin & Rlo & _).
  change (zc_avail_out zc2) with (zlen w) in Rlo.
  assert (ROL : 0 <= ir_out rx - ir_left rx < 2 ^ 32).
  { clear - Rlo HWB Rl0. lia. }
  pose proof (GzIL.DenLinkU.den_twin
                (ICall6.cvW regs (bv_unsigned sp) (FlGen6u.IP S As 0) ni no zc2 Z_NO_FLUSH 0 0 AddrU.f_zcalloc AddrU.f_zcfree)
                t zc2 Z_NO_FLUSH sx cx rx Hchk EQL ltac:(unfold ICall6.cvW; cbn [InflCtx6.cv_NI]; clear - Rin; lia)
                ROL) as DEN.
  rewrite DEN. cbn [fst snd].
  rewrite LNI in CONS, ZS'.
  pose proof (GzIL.LnRun.msteps_line_gz _ _ _ RUN) as RUN'.
  assert (HF : GzIL.RegsFull.rfull R') by exact (GzIL.RegsFull.msteps_full DUImg.psegs _ _ RUN' RF).
  unfold GzIL.RegsFull.rfull, GzIL.RegsFull.canon in HF.
  rewrite HF in RUN'.
  assert (E1' : Sem.reg_get R' 1 = ra) by exact (eq_trans A1 (Z_to_bv_bv_unsigned ra)).
  assert (E2' : Sem.reg_get R' 2 = sp) by exact (eq_trans A2 (Z_to_bv_bv_unsigned sp)).
  assert (KG : forall r, In r FlGen6u.FL_KEEP -> Sem.reg_get R' r = Sem.reg_get regs r).
  { intros r Hr. pose proof (KP r Hr) as E. unfold FlGen6u.FL_KEEP in Hr. cbn [In] in Hr.
    repeat (destruct Hr as [<-|Hr]; [exact E|]). destruct Hr. }
  rewrite E1', E2', (KG 3%bv ltac:(kin)), (KG 4%bv ltac:(kin)), (KG 8%bv ltac:(kin)), (KG 9%bv ltac:(kin)),
    (KG 18%bv ltac:(kin)), (KG 19%bv ltac:(kin)), (KG 20%bv ltac:(kin)), (KG 21%bv ltac:(kin)), (KG 22%bv ltac:(kin)),
    (KG 23%bv ltac:(kin)), (KG 24%bv ltac:(kin)), (KG 25%bv ltac:(kin)), (KG 26%bv ltac:(kin)), (KG 27%bv ltac:(kin)) in RUN'.
  exists R', m3, sx, cx, rx.
  split; [rewrite GzIL.LnRunG.ret_pc_land; exact RUN'|].
  split; [exact EQL|]. split; [exact A10|]. split; [exact FMOD|].
  split; [exact PUT|]. split; [exact OLN|]. split; [exact CONS|]. split; [exact IR'|]. split; [exact ZS'|].
  split; [exact HLD'| exact DT'].
Qed.

(** ** the R case's call *)
Lemma uwz : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (wz v) = v.
Proof.
  intros v H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  apply Z.mod_small. exact H.
Qed.

Lemma gzw_wz : forall v, gzw v = wz v.
Proof.
  intros v. unfold gzw. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). apply Zmod_mod.
Qed.

(** what the walk writes: its frame, the stream, the output window, the state's blocks *)
Definition Wr (sp_ S As W wn no nw : Z) : list (Z * Z) :=
  [(sp_ - 464, sp_); (S, S + 112); (no, no + nw); (As, As + 7176)] ++ (if W =? 0 then [] else [(W, W + wn)]).

Lemma outside_Wr_elim : forall sp_ S As W wn no nw x, outside (Wr sp_ S As W wn no nw) x ->
  ~ (sp_ - 464 <= x < sp_) /\ ~ (S <= x < S + 112) /\ ~ (no <= x < no + nw) /\ ~ (As <= x < As + 7176)
  /\ (W <> 0 -> ~ (W <= x < W + wn)).
Proof.
  intros sp_ S As W wn no nw x H. unfold Wr in H. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside] in H.
  - destruct H as (H1 & H2 & H3 & H4 & _). repeat split; try assumption. intros HW0. exfalso. exact (HW0 W0).
  - destruct H as (H1 & H2 & H3 & H4 & H5 & _). repeat split; try assumption. intros _. exact H5.
Qed.

Lemma outside_Wr_intro : forall sp_ S As W wn no nw x,
  ~ (sp_ - 464 <= x < sp_) -> ~ (S <= x < S + 112) -> ~ (no <= x < no + nw) -> ~ (As <= x < As + 7176) ->
  (W <> 0 -> ~ (W <= x < W + wn)) -> outside (Wr sp_ S As W wn no nw) x.
Proof.
  intros sp_ S As W wn no nw x H1 H2 H3 H4 H5. unfold Wr. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside].
  - repeat split; assumption.
  - repeat split; try assumption. exact (H5 W0).
Qed.

Lemma out_rs : forall (x : word) sp_ S As W wn no nout nw,
  0 <= sp_ - 464 -> sp_ < 2 ^ 64 -> 0 <= S < 2 ^ 64 -> 0 <= no < 2 ^ 64 -> 0 <= As < 2 ^ 64 -> 0 <= W < 2 ^ 64 ->
  nout <= nw ->
  outside (Wr sp_ S As W wn no nw) (bv_unsigned x) ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.outside x
    ((wz (sp_ - FlInf6u.FL_IFR), FlInf6u.FL_IFR) :: (wz S, 112) :: (wz no, nout)
     :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As W) wn)).
Proof.
  intros x sp_ S As W wn no nout nw B1 B2 B3 B4 B5 B6 NW H.
  destruct (outside_Wr_elim _ _ _ _ _ _ _ _ H) as (X1 & X2 & X3 & X4 & X5).
  assert (EIB : FlGen6u.iblocks (FlGen6u.IP S As W) wn = (As, 7176) :: (if W =? 0 then [] else [(W, wn)])) by reflexivity.
  rewrite EIB. unfold FlInf6u.FL_IFR, FlGen6u.wz.
  destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [map fst snd OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.outside];
    unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.in_rng; rewrite ?uwz by (clear - B1 B2 B3 B4 B5 B6; lia).
  - repeat split; try exact I; intros HH;
      first [apply X1; clear - HH; lia | apply X2; clear - HH; lia | apply X3; clear - HH NW; lia
            | apply X4; clear - HH; lia].
  - repeat split; try exact I; intros HH;
      first [apply X1; clear - HH; lia | apply X2; clear - HH; lia | apply X3; clear - HH NW; lia
            | apply X4; clear - HH; lia | apply (X5 W0); clear - HH; lia].
Qed.

Lemma out_As : forall (x : word) S As wn, 0 <= As < 2 ^ 64 -> ~ (As <= bv_unsigned x < As + 7176) ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.outside x (FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP S As 0) wn)).
Proof.
  intros x S As wn B H.
  assert (EIB : FlGen6u.iblocks (FlGen6u.IP S As 0) wn = [(As, 7176)]) by reflexivity.
  rewrite EIB. unfold FlGen6u.wz. cbn [map fst snd OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.outside].
  unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.in_rng. rewrite uwz by exact B.
  repeat split; try exact I. intros HH. apply H. clear - HH. lia.
Qed.

Lemma win_some : forall (i : istate ptr), win_addr_u addr i <> 0 -> exists pw, ii_w i = Some pw /\ addr pw = win_addr_u addr i.
Proof.
  intros i H. unfold win_addr_u in *. destruct (ii_w i) as [pw|]; [exists pw; split; reflexivity| exfalso; apply H; reflexivity].
Qed.

Lemma iblocks_some : forall (i : istate ptr) pw, ii_w i = Some pw ->
  iblocks i = [(ii_s i, SIZEOF_inflate_state); (pw, arr_len (is_window (ii_x i)))].
Proof. intros i pw E. unfold iblocks. rewrite E. reflexivity. Qed.

Lemma fp_ib_in : forall (l : list (ptr * Z)) p n, In (p, n) l -> In (addr p, addr p + n) (fp_of addr l).
Proof. intros l p n H. unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact H]. Qed.

Lemma disj_ib : forall (i : istate ptr) S a n, disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) a n ->
  (a + n <= S \/ S + 112 <= a) /\ (a + n <= addr (ii_s i) \/ addr (ii_s i) + 7176 <= a)
  /\ (forall pw, ii_w i = Some pw -> a + n <= addr pw \/ addr pw + arr_len (is_window (ii_x i)) <= a).
Proof.
  intros i S a n H. unfold iblocks, fp_of in H. destruct (ii_w i) as [pw|] eqn:E; cbn [map fst snd disjoint_from] in H;
    unfold ZSTREAM_SIZE, SIZEOF_inflate_state in H.
  - destruct H as (H1 & H2 & H3 & _). split; [exact H1|]. split; [exact H2|]. intros pw' E'. injection E' as <-. exact H3.
  - destruct H as (H1 & H2 & _). split; [exact H1|]. split; [exact H2|]. intros pw' E'. discriminate E'.
Qed.

Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis L_mi : law_mem_inv DUImg.psegs env.
Hypothesis L_stk : law_stk DUImg.psegs env.
Hypothesis L_own : law_own_write DUImg.psegs addr env frame.
Hypothesis L_cw : law_client_write DUImg.psegs env frame client.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_lo : law_lo_img env 0x62000.
Hypothesis L_cstk : law_client_stack env client.
(* G4 (ii): genv's coming `bv_unsigned sp <= 2 ^ 47` (       's slot); a named premise until it lands *)
Hypothesis L_sp47 : forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp <= 2 ^ 47.

(** MgU.GzR.GzReadCallsG.inflate_specN's result relation, word for word *)
Definition RPOST (O : list (ptr * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
  : istate ptr * Z * list Z * Z * option (list Z) -> St -> mem -> word -> Prop :=
  fun r _ m' a0' =>
       let '(i', used, outb, rc, msg) := r in
       a0' = gzw rc /\ in_int rc /\ MgU.GzR.GzReadCallsG.inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
       /\ (exists p1' p2', rw_cells DUImg.psegs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i')
                                                       (no + zlen outb) (zlen w - zlen outb) (i_tout i') p1' p2'))
       /\ u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
       /\ zriUI addr m' S i'
       /\ (exists nb, iblocks i' = iblocks i ++ nb
                      /\ ivs_disjoint (fp_of addr nb)
                      /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr nb)
                      /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv)
                                                  (fp_of addr (O ++ iblocks i)))
                                (fp_of addr nb))
       /\ match msg with
          | None => rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
          | Some bs => exists P, rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr DUImg.psegs m' P bs
                        /\ ro_bytes DUImg.psegs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                        /\ exists sl, ro_bytes DUImg.psegs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                      /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
          end.

Lemma case_R_call : forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
    (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (st : St) (lo : Z) s0m zr0,
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  MgU.GzR.GzReadCallsG.dst_ok addr (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: MgU.GzR.GzReadCallsG.istate_fp addr iblocks S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  env c st m (O ++ iblocks i) sp tp lo ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  zriUI addr m S i -> bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) ->
  owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)] ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb) ->
  kx_off addr (O ++ iblocks i) sp Kx -> (X = [] \/ (client c st sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)) ->
  lo <= bv_unsigned sp - 1024 -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH = ((s0m, zr0), None) ->
  implM DUImg.psegs (mret (ifin i (ii_w i) (s0m, zr0))) st
    (gz_post DUImg.psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m lo X Kx
       (fun r => O ++ iblocks (fst (fst (fst (fst r))))) (RPOST O S ni no i inb w))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz MgU.GzR.GzReadCallsG.GZC_INFLATE) fc None m (seg_rom DUImg.psegs)).
Proof.
  intros O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c st lo s0m zr0 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX LOSP SP16 FC0 EX0.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LO0.
  pose proof (L_sp47 _ _ _ _ _ _ _ ENV) as SP47.
  destruct (stageA O S ni i m c st sp tp lo inb ENV ZRI OWI) as (t & SQ & SAt & UT & WT & LT & NI16).
  pose proof ZRI as ((SMx & _) & WN0 & WB0).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & WR & APs & IV).
  destruct (pre_zs m S ni (zlen inb) no (zlen w) p1 p2 (ii_z i) (addr (ii_s i)) ZH ZP) as (jdt & IZ & ZDT & DTR & MSGR & ZRG).
  destruct ZRG as (ADL & TIN & TOUT).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WLs & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  set (sp_ := bv_unsigned sp) in *.
  (* the state's blocks *)
  assert (INS : In (ii_s i, SIZEOF_inflate_state) (iblocks i)) by (left; reflexivity).
  destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
              ltac:(apply in_or_app; right; exact INS)) as (A16' & A16 & ALO & AIMG).
  unfold SIZEOF_inflate_state in ALO, AIMG.
  assert (WFACT : win_addr_u addr i <> 0 -> exists pw, ii_w i = Some pw /\ addr pw = win_addr_u addr i
                    /\ win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo
                    /\ arr_len (is_window (ii_x i)) = 2 ^ is_wbits t).
  { intros HW0. destruct (win_some i HW0) as (pw & EIW & EPW).
    destruct (WI HW0) as (Wb & WL & _ & _).
    assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
    destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
                ltac:(apply in_or_app; right; exact INW)) as (_ & W16 & WLO & _).
    rewrite <- WLs, WL in WLO. rewrite EPW in W16, WLO.
    exists pw. split; [exact EIW|]. split; [exact EPW|]. split; [exact W16|]. split; [exact WLO|]. rewrite <- WLs. exact WL. }
  assert (WR64 : 0 <= win_addr_u addr i < 2 ^ 64).
  { destruct (Z.eq_dec (win_addr_u addr i) 0) as [E|E]; [rewrite E; clear; lia|].
    destruct (WI E) as (Wb & WL & (Wp0 & _) & W47). rewrite WL in W47.
    pose proof (Z.pow_pos_nonneg 2 (is_wbits t) ltac:(clear; lia) ltac:(clear - Wb; lia)) as P2.
    clear - Wp0 W47 P2. lia. }
  (* the output window *)
  assert (OUTF : 0 < no /\ no + zlen w < 2 ^ 63 /\ (no + zlen w <= 0x10000 \/ 0x62000 <= no) /\ (sp_ <= no \/ no + zlen w <= lo)).
  { destruct DST as [(EX & OW)|EX].
    - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OW)
        as (lo' & hi' & _ & L1 & L2 & L3 & _ & L5 & L6).
      clear - L1 L2 L3 L5 L6 LOSP SP47 HW. split; [lia|]. split; [lia|]. split; [lia| right; lia].
    - destruct CLX as [EX'|(CL & N0 & N63)]; [rewrite EX' in EX; discriminate|].
      split; [exact N0|]. split; [exact N63|]. split; [apply XIMG; rewrite EX; discriminate|].
      destruct (L_cstk _ _ _ _ _ _ _ _ _ ENV CL) as [L|L]; [right; exact L| left; exact L]. }
  destruct OUTF as (NO0 & NOB & NOI & NOSP).
  (* the input *)
  destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWI)
    as (li & hi & _ & I1 & I2 & I3 & _ & I5 & I6).
  assert (NIB : ni + zlen inb <= lo) by (clear - I2 I5; lia).
  assert (NII : ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) by (clear - I1 I2 I6; lia).
  (* P4c's BSV: binv_saved on the twin *)
  assert (BSV : InflateInv.binv_saved t).
  { destruct SMx as ((_ & SIx & BSx & _) & _ & _ & _). exact (GzIL.TwinB.binv_saved_SEQ (ii_x i) t BSx SIx SQ). }
  (* the stream *)
  pose proof OWS as OWS0. unfold owned_in in OWS0. apply Forall_cons_iff in OWS0. destruct OWS0 as [(ls & hs & HsIn & Ls1 & Ls2) _].
  cbn [fst snd] in Ls1, Ls2. unfold ZSTREAM_SIZE in Ls2.
  destruct (fp_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo ls hs ENV HsIn) as (_ & _ & Ls3 & _).
  assert (SLO : S + 112 <= lo) by (clear - Ls2 Ls3; lia).
  (* apart from the stream and the blocks *)
  destruct (disj_ib i S no (zlen w) DJO) as (SNO & ANO & WNO0).
  destruct (disj_ib i S ni (zlen inb) DJI) as (SNI & ANI & WNI0).
  assert (WNO : win_addr_u addr i <> 0 -> no + zlen w <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= no).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNO0 pw EIW). }
  assert (WNI : win_addr_u addr i <> 0 -> ni + zlen inb <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= ni).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNI0 pw EIW). }
  assert (WLO : win_addr_u addr i <> 0 -> win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo).
  { intros HW0. destruct (WFACT HW0) as (pw & _ & _ & W16 & WL2 & _). split; [exact W16| exact WL2]. }
  assert (WZH : wr_at DUImg.psegs m S 48).
  { apply (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.SysStep.rw_cells_wr_at DUImg.psegs m S _ 48 ZH).
    rewrite zs_head_size. unfold ZSTREAM_PUB. clear. cbn. lia. }
  pose proof (GzIL.RodU.rod6_of_mem_inv_u m MI) as ICT.
  assert (LOSP' : lo + 1024 <= sp_) by (clear - LOSP; lia).
  (* the twin's run and the model's *)
  destruct (inflate_p ivar_ref None t (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                                         (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt))) Z_NO_FLUSH)
    as [[t' zr2] ask2] eqn:EX2.
  assert (ZC2 : InflateInvCall.zcall_ok (InflateIeqApi.zc_dt (izc i inb (zlen w)) (dt_of jdt))).
  { unfold InflateInvCall.zcall_ok. unfold izc, InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
    split; [unfold zlength; rewrite length_map; clear - HN; unfold zlen in HN; lia|].
    split; [clear - HW; lia|]. split; [exact TIN|]. split; [exact TOUT|]. split; [exact ADL| exact DTR]. }
  destruct (IInflPostU.model_R (ii_x i) t (izc i inb (zlen w)) (dt_of jdt) s0m zr0 None t' zr2 ask2
              (proj1 SMx) (proj1 (proj2 SMx)) SQ ZC2 EX0 EX2) as (_ & _ & _ & EA & _ & _).
  destruct (stageB F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              m S (addr (ii_s i)) (win_addr_u addr i) ni no lo t (ii_z i) inb w jdt
              SAt UT WT LT IZ ZDT DTR MSGR ADL TIN TOUT SRC WIN STK WZH HW HN LO0 LOSP' SP16 NI16 NIB
              NO0 NOB NOI NOSP NIO SNO ANO WNO SNI ANI WNI SLO A16 ALO WLO NII SP47 ICT BSV
              ltac:(rewrite EX2, EA; reflexivity))
    as (R' & m' & nout & RUN & A10 & NOUT & FMOD & EN & CONS & IR' & ZS' & HLD' & WB' & DT').
  rewrite EX2 in A10, EN, CONS, IR', ZS', HLD', WB', DT'. cbn [fst snd] in A10, EN, CONS, IR', ZS', HLD', WB', DT'.
  (* memory after the run *)
  destruct (GzIL.MemRun.msteps_mem DUImg.psegs _ _ RUN MI) as (MI' & WM). cbn [ms_mem] in MI', WM.
  destruct FMOD as (FM & GR).
  assert (RG0 : 0 <= sp_ - 464 /\ 0 <= S < 2 ^ 64 /\ 0 <= no < 2 ^ 64 /\ 0 <= addr (ii_s i) < 2 ^ 64).
  { destruct PP as (PP0 & _).
    split; [clear - LO0 LOSP'; lia|]. split; [clear - PP0 P47; lia|]. split; [clear - NO0 NOB HW; lia|].
    clear - LO0 LOSP' RSP A16' ALO; lia. }
  destruct RG0 as (RG1 & RG2 & RG3 & RG4).
  assert (MUr : munch (Wr sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no (zlen w)) m m').
  { intros x Hx. apply FM. apply (out_rs x sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no nout (zlen w));
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| exact WR64| clear - NOUT; lia| exact Hx]. }
  assert (UNT : forall x, no + nout <= x < no + zlen w -> m' (wa x) = m (wa x)).
  { intros x Hx. apply FM. unfold wa.
    apply (out_rs (wz x) sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no nout nout);
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| exact WR64| clear; lia|].
    rewrite uwz by (clear - Hx NOUT NO0 NOB; lia).
    apply outside_Wr_intro.
    - clear - Hx NOSP LOSP' NOUT. lia.
    - clear - Hx SNO NOUT. lia.
    - clear - Hx. lia.
    - clear - Hx ANO NOUT. lia.
    - intros HW0. pose proof (WNO HW0) as Q. clear - Hx Q NOUT. lia. }
  assert (MU' : munch ((lo, sp_) :: fp_of addr (O ++ iblocks i) ++ [(no, no + zlen w)]) m m').
  { intros x Hx. apply MUr. cbn [outside] in Hx. destruct Hx as (Hx1 & Hx2). apply MgU.GzIL.PostG.outside_app in Hx2.
    destruct Hx2 as (Hx2 & Hx3). cbn [outside] in Hx3. destruct Hx3 as (Hx3 & _).
    apply outside_Wr_intro.
    - clear - Hx1 LOSP. lia.
    - pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ HsIn Hx2) as N. clear - N Ls1 Ls2. lia.
    - exact Hx3.
    - pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ ltac:(apply in_or_app; right; exact INS)) Hx2) as N.
      unfold SIZEOF_inflate_state in N. exact N.
    - intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL).
      assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
      pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ ltac:(apply in_or_app; right; exact INW)) Hx2) as N.
      rewrite EPW, EAL in N. exact N. }
  assert (KP : keeps DUImg.psegs Kx m m').
  { intros x Hx. split; [| apply WM].
    destruct (GzP.GzCall.not_outside_in Kx (bv_unsigned x) Hx) as (k1 & k2 & Hk & Hkx).
    apply MUr.
    unfold disj_all in DJK. rewrite Forall_forall in DJK. pose proof (DJK _ Hk) as Dk. cbn [fst snd] in Dk.
    pose proof (disjoint_outside _ k1 (k2 - k1) (bv_unsigned x) Dk ltac:(clear - Hkx; lia)) as Ok.
    unfold MgU.GzR.GzReadCallsG.istate_fp, ZSTREAM_PUB, ZSTREAM_SIZE in Ok. cbn [outside] in Ok.
    destruct Ok as (Ok1 & Ok2 & Ok3 & Ok4).
    unfold kx_off in KX. rewrite Forall_forall in KX. pose proof (KX _ Hk) as Kk.
    apply outside_Wr_intro.
    - destruct Kk as [OWk|SPk].
      + destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWk)
          as (lk & hk & _ & K1 & K2 & _ & _ & K5 & _). cbn [fst snd] in K1, K2.
        clear - K2 K5 Hkx LOSP. lia.
      + cbn [fst] in SPk. clear - SPk Hkx. lia.
    - clear - Ok1 Ok3. lia.
    - exact Ok2.
    - pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ INS) Ok4) as N. unfold SIZEOF_inflate_state in N. exact N.
    - intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL).
      assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
      pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ INW) Ok4) as N.
      rewrite EPW, EAL in N. exact N. }
  assert (CLX' : X = [] \/ client c st sp no (zlen w)) by (destruct CLX as [E|(CL & _)]; [left; exact E| right; exact CL]).
  destruct (MgU.GzIL.PostG.own_or_client DUImg.psegs addr env frame client L_mi L_own L_cw L_trans L_mono c st m m' (O ++ iblocks i)
              sp tp lo X no (zlen w) ENV DST CLX' MU' WM MI') as (ENV' & FR).
  (* the post *)
  pose proof (IInflPostU.postR addr m m' S ni no i inb w jdt t p1 p2 nout s0m zr0 None t' zr2 ask2 EX0 EX2 SMx SQ SAt UT
                WT WN0 WB0 ZH WIN HW HN DTR GR WM MI' UNT EN IR' ZS' HLD') as PR.
  unfold ifin in PR. cbv beta iota zeta in PR.
  destruct PR as (ERC & RI & RR & CU & OL & ZH' & WOUT & BYT & ZRI' & EIB & MSG').
  eapply (MgU.GzIL.PostG.close_ret DUImg.psegs env frame (ifin i (ii_w i) (s0m, zr0))).
  - exact RUN.
  - exact FC0.
  - change (env c st m' (O ++ iblocks (mkIState s0m (zr_strm zr0) (ii_s i) (ii_w i))) sp tp lo).
    rewrite EIB. exact ENV'.
  - exact FR.
  - exact KP.
  - unfold RPOST, ifin. cbv beta iota zeta.
    split; [rewrite A10, ERC, gzw_wz; reflexivity|].
    split; [exact RI|]. split; [exact RR|]. split; [exact CU|]. split; [exact OL|]. split; [exact ZH'|].
    split; [exact WOUT|]. split; [exact BYT|]. split; [exact ZRI'|].
    split; [| exact MSG'].
    exists []. rewrite app_nil_r. split; [exact EIB|]. cbn. split; [exact I|]. split; constructor.
Qed.

(** ** the W case: the walk to malloc, malloc, and what holds after it *)
Variable gops : gz_ops (@M St) ptr DS (istate ptr).
Variable cstack_of : gz_callee -> Z.
Hypothesis MALLOC : malloc_spec DUImg.psegs gops MgU.Gz.GzPcU.gzio_callee_pc_u cstack_of addr env frame.
Hypothesis L_push : law_push DUImg.psegs addr env.
Hypothesis L_pop : law_pop DUImg.psegs env.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_csp : law_client_sp client.
Hypothesis L_ckeep : law_client_keep frame client.
Variable inflate_stack : Z.
Hypothesis STK_F : 1024 <= inflate_stack.
Hypothesis STK_M : 320 + cstack_of CMalloc <= inflate_stack.
Hypothesis FRESH : gfresh_spec DUImg.psegs gops addr.
Hypothesis L_perm : law_perm env.
Hypothesis L_cframe : law_client_frame frame client.
Hypothesis L_csep : law_client_sep addr env client.
(** inflate_den's post (IInflPostU.PostD's D1-D6):        's GzI/IRealSPost a5e4758b *)
Lemma DD1 : forall s zc flush, InflateInvCall.UI s -> InflateInvCall.zcall_ok zc -> InflateInvW.WCL s ->
  InflateInvCall.UI (fst (inflate_den ivar_ref s zc flush))
  /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateCall.IPOST zc (snd (inflate_den ivar_ref s zc flush)).
Proof. exact (IRealSPost.inflate_den_post ivar_ref). Qed.
Lemma DD2 : forall s zc flush, InflateInvCall.UI s -> InflateInvW.WCL s -> is_bits s <= 39 ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateCarDef.LXSw s ->
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  snd (inflate_p ivar_ref None s zc flush) <> None ->
  let s' := fst (inflate_den ivar_ref s zc flush) in
  InflateInvCall.UI s' /\ InflateInvW.WCL s' /\ is_bits s' <= 39 /\ OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateCarDef.LXSw s'.
Proof. exact IRealSPost.smod_inflate_den. Qed.
Lemma DD3 : forall s zc flush, InflateInvC.UIc s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> InflateInvC.UIc (fst (inflate_den ivar_ref s zc flush)).
Proof. exact (IRealSPost.inflate_den_uic ivar_ref). Qed.
Lemma DD4 : forall s zc flush, InflateInvC.UIc (iset_head s 0) -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (inflate_den ivar_ref s zc flush) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof. exact (IRealSPost.infl_result_den_uic ivar_ref). Qed.
Lemma DD5 : forall s zc flush, is_mode s <> SYNC ->
  let s' := fst (inflate_den ivar_ref s zc flush) in is_wrap s' = is_wrap s /\ is_mode s' <> SYNC.
Proof. exact (IRealSPost.inflate_den_wn ivar_ref). Qed.
Lemma DD6 : forall s zc flush, arr_len (is_window (fst (inflate_den ivar_ref s zc flush))) = arr_len (is_window s).
Proof. exact (IRealSPost.inflate_den_wl ivar_ref). Qed.

Lemma gz_bytes_unsigned : forall bs : list byte, gz_bytes (map (fun b : byte => bv_unsigned b) bs) = bs.
Proof.
  intros bs. unfold gz_bytes. induction bs as [|b bs IH]; [reflexivity|].
  cbn [map]. f_equal; [| exact IH].
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small. apply bv_unsigned_in_range.
Qed.

(** a walk's writes (Wr) as owned / free-stack / output writes *)
Lemma munch_own : forall (m m' : mem) (OO : list (ptr * Z)) lo sp_ S As Wv wn no nw,
  munch (Wr sp_ S As Wv wn no nw) m m' -> lo <= sp_ - 1024 ->
  (exists ls hs, In (ls, hs) (fp_of addr OO) /\ ls <= S /\ S + 112 <= hs) ->
  In (As, As + 7176) (fp_of addr OO) ->
  (Wv <> 0 -> In (Wv, Wv + wn) (fp_of addr OO)) ->
  munch ((lo, sp_) :: fp_of addr OO ++ [(no, no + nw)]) m m'.
Proof.
  intros m m' OO lo sp_ S As Wv wn no nw MUr LOSP (ls & hs & HsIn & Ls1 & Ls2) INA INW x Hx.
  apply MUr. cbn [outside] in Hx. destruct Hx as (Hx1 & Hx2). apply MgU.GzIL.PostG.outside_app in Hx2.
  destruct Hx2 as (Hx2 & Hx3). cbn [outside] in Hx3. destruct Hx3 as (Hx3 & _).
  apply outside_Wr_intro.
  - clear - Hx1 LOSP. lia.
  - pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ HsIn Hx2) as N. clear - N Ls1 Ls2. lia.
  - exact Hx3.
  - exact (MgU.GzIL.PostG.outside_In _ _ _ _ INA Hx2).
  - intros HW0. exact (MgU.GzIL.PostG.outside_In _ _ _ _ (INW HW0) Hx2).
Qed.

(** the kept intervals of a walk's writes *)
Lemma keeps_wr : forall (m m' : mem) Kx lo sp_ S As Wv wn no nw,
  munch (Wr sp_ S As Wv wn no nw) m m' -> wmono DUImg.psegs m m' -> lo <= sp_ - 1024 ->
  (forall k1 k2 x, In (k1, k2) Kx -> k1 <= x < k2 ->
     (x < lo \/ sp_ <= x) /\ ~ (S <= x < S + 112) /\ ~ (no <= x < no + nw) /\ ~ (As <= x < As + 7176)
     /\ (Wv <> 0 -> ~ (Wv <= x < Wv + wn))) ->
  keeps DUImg.psegs Kx m m'.
Proof.
  intros m m' Kx lo sp_ S As Wv wn no nw MUr WM LOSP HK x Hx. split; [| apply WM].
  destruct (GzP.GzCall.not_outside_in Kx (bv_unsigned x) Hx) as (k1 & k2 & Hk & Hkx).
  apply MUr. destruct (HK k1 k2 (bv_unsigned x) Hk Hkx) as (F1 & F2 & F3 & F4 & F5).
  apply outside_Wr_intro; [clear - F1 LOSP; lia | exact F2 | exact F3 | exact F4 | exact F5].
Qed.

Lemma RG_trans : forall R (m1 m2 m3 : mem), GzIL.InflPostR2U.RG R m1 m2 -> GzIL.InflPostR2U.RG R m2 m3 ->
  GzIL.InflPostR2U.RG R m1 m3.
Proof.
  intros R m1 m2 m3 H1 H2 x Hx. destruct (H1 x Hx) as [A1 B1]. destruct (H2 x Hx) as [A2 B2].
  split; [intros H; apply A2, A1, H| intros H; apply B2, B1, H].
Qed.

Lemma RG_eqpt : forall R (m m' : mem), (forall x : word, ~ outside R (bv_unsigned x) -> m' x = m x) ->
  GzIL.InflPostR2U.RG R m m'.
Proof.
  intros R m m' E x Hx. split; [rewrite (E x Hx); exact (fun H => H)|].
  intros H. rewrite (MgU.GzIL.PostG.wview_ext DUImg.psegs m' m x (E x Hx)). exact H.
Qed.

Lemma stk_eq : forall (m m' : mem) a b, stk DUImg.psegs m a b -> (forall x, a <= x < b -> m' (wa x) = m (wa x)) ->
  stk DUImg.psegs m' a b.
Proof.
  intros m m' a b (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|]. intros x Hx.
  destruct (H x Hx) as [W (y & Y)]. split; [rewrite (MgU.GzIL.PostG.wview_ext DUImg.psegs m' m _ (E x Hx)); exact W|].
  exists y. unfold mrd in *. rewrite (E x Hx). exact Y.
Qed.

Lemma keeps_of_eq : forall K (m m' : mem), (forall x : word, ~ outside K (bv_unsigned x) -> m' x = m x) ->
  keeps DUImg.psegs K m m'.
Proof.
  intros K m m' E x Hx. split; [exact (E x Hx)|].
  intros H. rewrite (MgU.GzIL.PostG.wview_ext DUImg.psegs m' m x (E x Hx)). exact H.
Qed.

Lemma fp_keep : forall (OO : list (ptr * Z)) (m m' : mem) a b, keeps DUImg.psegs (fp_of addr OO) m m' ->
  In (a, b) (fp_of addr OO) -> forall x : word, a <= bv_unsigned x < b -> m' x = m x.
Proof.
  intros OO m m' a b KP Hin x Hx. refine (proj1 (KP x _)).
  intros Ho. exact (MgU.GzIL.PostG.outside_In _ _ _ _ Hin Ho Hx).
Qed.

Lemma own_keep : forall (OO : list (ptr * Z)) (m m' : mem) a b, keeps DUImg.psegs (fp_of addr OO) m m' ->
  owned_in addr OO [(a, b)] -> forall x : word, a <= bv_unsigned x < b -> m' x = m x.
Proof.
  intros OO m m' a b KP OW x Hx. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(l' & h' & Hin & L1 & L2) _]. cbn [fst snd] in L1, L2.
  apply (fp_keep OO m m' l' h' KP Hin x). clear - L1 L2 Hx. lia.
Qed.

(** what holds when malloc returns to updatewindow (FL_A_ZB) with [r]: the twin, the machine state, TWF at the new
    memory, env back at sp, the frame and the kept intervals from the call's entry, the output past the walk's put *)
Definition PMF (S ni no : Z) (i : istate ptr) (inb w : list Z) (n : Z) (c : Cl) (st : St) (m : mem)
    (O : list (ptr * Z)) (sp tp : word) (lo : Z) (X Kx : list (Z * Z)) (R0 : bvmap 5 word)
    (r : option ptr) (st2 : St) (ms2 : machine_state) : Prop :=
  exists (t : inflate_state) (jdt : list byte) (RW R2 F2 : bvmap 5 word) (fc2 : bv 32) (m2 : mem) (nout1 : Z),
    InflateIeq.SEQ (ii_x i) t
    /\ srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S (ii_z i) t (addr (ii_s i)) 0
    /\ InflateInvC.UIc t /\ InflateInvW.WCL t /\ - 2 ^ 31 <= dt_of jdt < 2 ^ 31
    /\ snd (inflate_p ivar_ref None t (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                                       (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt))) Z_NO_FLUSH) = Some n
    /\ ms2 = MS R2 F2 (wz FlInf6u.FL_A_ZB) fc2 None m2 (seg_rom DUImg.psegs) /\ GzIL.RegsFull.rfull R2 /\ frm0 fc2
    /\ Sem.reg_get R2 10 = wz (match r with Some pw => addr pw | None => 0 end)
    /\ Sem.reg_get R2 2 = wz (bv_unsigned sp - FlInf6u.FL_ZWD)
    /\ (forall rg, In rg FlGen6u.FL_KEEP -> Sem.reg_get R2 rg = Sem.reg_get RW rg)
    /\ ICall6.TWF R0 RW (FlGen6u.IP S (addr (ii_s i)) 0) ni no t
         (mkZCall (map (fun v => v mod 256) inb) (zlen w) (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt)))
         Z_NO_FLUSH AddrU.f_zcalloc AddrU.f_zcfree n m2
    /\ env c st2 m2 (match r with Some pw => (pw, n) :: O ++ iblocks i | None => O ++ iblocks i end) sp tp lo
    /\ frame c st st2 m m2 sp X /\ keeps DUImg.psegs Kx m m2 /\ mem_inv DUImg.psegs m2
    /\ GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m2
    /\ 0 <= nout1 <= zlen w /\ (forall x, no + nout1 <= x < no + zlen w -> m2 (wa x) = m (wa x))
    /\ (exists sx cx rx, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.inf_loop ivar_ref Z_NO_FLUSH
                           (InflateInvApi.W1M t (icall_of_zcall (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                                                  (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt)))))
                         = (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.SLeave, mkW sx cx rx) /\ ir_put rx = nout1)
    /\ match r with
       | Some pw => 0 < addr pw /\ addr pw + n < 2 ^ 63 /\ wr_at DUImg.psegs m2 (addr pw) n
                    /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at DUImg.psegs m2 (addr pw) bs)
                    /\ Forall (fun iv => addr pw + n <= fst iv \/ snd iv <= addr pw) (fp_of addr (O ++ iblocks i))
       | None => True
       end.

Lemma case_W_call : forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
    (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (st : St) (lo : Z) (n : Z) (A0 : Type) (K : option ptr -> @M St A0)
    (Q : A0 -> St -> machine_state -> Prop),
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  MgU.GzR.GzReadCallsG.dst_ok addr (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: MgU.GzR.GzReadCallsG.istate_fp addr iblocks S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  env c st m (O ++ iblocks i) sp tp lo ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  zriUI addr m S i -> bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) ->
  owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)] ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb) ->
  kx_off addr (O ++ iblocks i) sp Kx -> (X = [] \/ (client c st sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)) ->
  lo <= bv_unsigned sp - 1024 -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ii_w i = None -> lo + 320 + cstack_of CMalloc <= bv_unsigned sp ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) = Some n ->
  (forall r st2 ms2, PMF S ni no i inb w n c st m O sp tp lo X Kx
       (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       r st2 ms2 -> implM DUImg.psegs (K r) st2 Q ms2) ->
  implM DUImg.psegs (mbind (gmalloc gops n) K) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz MgU.GzR.GzReadCallsG.GZC_INFLATE) fc None m (seg_rom DUImg.psegs)).
Proof.
  intros O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c st lo n A0 K Q HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX LOSP SP16 FC0 EW0 LOSPM ASK0 HK.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LO0.
  pose proof (L_sp47 _ _ _ _ _ _ _ ENV) as SP47.
  destruct (stageA O S ni i m c st sp tp lo inb ENV ZRI OWI) as (t & SQ & SAt & UT & WT & LT & NI16).
  pose proof ZRI as ((SMx & _) & WN0 & WB0).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & WR & APs & IV).
  destruct (pre_zs m S ni (zlen inb) no (zlen w) p1 p2 (ii_z i) (addr (ii_s i)) ZH ZP) as (jdt & IZ & ZDT & DTR & MSGR & ZRG).
  destruct ZRG as (ADL & TIN & TOUT).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WLs & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  set (sp_ := bv_unsigned sp) in *.
  (* the state's blocks *)
  assert (INS : In (ii_s i, SIZEOF_inflate_state) (iblocks i)) by (left; reflexivity).
  destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
              ltac:(apply in_or_app; right; exact INS)) as (A16' & A16 & ALO & AIMG).
  unfold SIZEOF_inflate_state in ALO, AIMG.
  assert (WFACT : win_addr_u addr i <> 0 -> exists pw, ii_w i = Some pw /\ addr pw = win_addr_u addr i
                    /\ win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo
                    /\ arr_len (is_window (ii_x i)) = 2 ^ is_wbits t).
  { intros HW0. destruct (win_some i HW0) as (pw & EIW & EPW).
    destruct (WI HW0) as (Wb & WL & _ & _).
    assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
    destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
                ltac:(apply in_or_app; right; exact INW)) as (_ & W16 & WLO & _).
    rewrite <- WLs, WL in WLO. rewrite EPW in W16, WLO.
    exists pw. split; [exact EIW|]. split; [exact EPW|]. split; [exact W16|]. split; [exact WLO|]. rewrite <- WLs. exact WL. }
  assert (WR64 : 0 <= win_addr_u addr i < 2 ^ 64).
  { destruct (Z.eq_dec (win_addr_u addr i) 0) as [E|E]; [rewrite E; clear; lia|].
    destruct (WI E) as (Wb & WL & (Wp0 & _) & W47). rewrite WL in W47.
    pose proof (Z.pow_pos_nonneg 2 (is_wbits t) ltac:(clear; lia) ltac:(clear - Wb; lia)) as P2.
    clear - Wp0 W47 P2. lia. }
  (* the output window *)
  assert (OUTF : 0 < no /\ no + zlen w < 2 ^ 63 /\ (no + zlen w <= 0x10000 \/ 0x62000 <= no) /\ (sp_ <= no \/ no + zlen w <= lo)).
  { destruct DST as [(EX & OW)|EX].
    - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OW)
        as (lo' & hi' & _ & L1 & L2 & L3 & _ & L5 & L6).
      clear - L1 L2 L3 L5 L6 LOSP SP47 HW. split; [lia|]. split; [lia|]. split; [lia| right; lia].
    - destruct CLX as [EX'|(CL & N0 & N63)]; [rewrite EX' in EX; discriminate|].
      split; [exact N0|]. split; [exact N63|]. split; [apply XIMG; rewrite EX; discriminate|].
      destruct (L_cstk _ _ _ _ _ _ _ _ _ ENV CL) as [L|L]; [right; exact L| left; exact L]. }
  destruct OUTF as (NO0 & NOB & NOI & NOSP).
  (* the input *)
  destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWI)
    as (li & hi & _ & I1 & I2 & I3 & _ & I5 & I6).
  assert (NIB : ni + zlen inb <= lo) by (clear - I2 I5; lia).
  assert (NII : ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) by (clear - I1 I2 I6; lia).
  (* P4c's BSV: binv_saved on the twin *)
  assert (BSV : InflateInv.binv_saved t).
  { destruct SMx as ((_ & SIx & BSx & _) & _ & _ & _). exact (GzIL.TwinB.binv_saved_SEQ (ii_x i) t BSx SIx SQ). }
  (* the stream *)
  pose proof OWS as OWS0. unfold owned_in in OWS0. apply Forall_cons_iff in OWS0. destruct OWS0 as [(ls & hs & HsIn & Ls1 & Ls2) _].
  cbn [fst snd] in Ls1, Ls2. unfold ZSTREAM_SIZE in Ls2.
  destruct (fp_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo ls hs ENV HsIn) as (_ & _ & Ls3 & _).
  assert (SLO : S + 112 <= lo) by (clear - Ls2 Ls3; lia).
  (* apart from the stream and the blocks *)
  destruct (disj_ib i S no (zlen w) DJO) as (SNO & ANO & WNO0).
  destruct (disj_ib i S ni (zlen inb) DJI) as (SNI & ANI & WNI0).
  assert (WNO : win_addr_u addr i <> 0 -> no + zlen w <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= no).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNO0 pw EIW). }
  assert (WNI : win_addr_u addr i <> 0 -> ni + zlen inb <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= ni).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNI0 pw EIW). }
  assert (WLO : win_addr_u addr i <> 0 -> win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo).
  { intros HW0. destruct (WFACT HW0) as (pw & _ & _ & W16 & WL2 & _). split; [exact W16| exact WL2]. }
  assert (WZH : wr_at DUImg.psegs m S 48).
  { apply (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.SysStep.rw_cells_wr_at DUImg.psegs m S _ 48 ZH).
    rewrite zs_head_size. unfold ZSTREAM_PUB. clear. cbn. lia. }
  pose proof (GzIL.RodU.rod6_of_mem_inv_u m MI) as ICT.
  assert (LOSP' : lo + 1024 <= sp_) by (clear - LOSP; lia).
  (* the twin's run and the model's *)
  destruct (inflate_p ivar_ref None t (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                                         (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt))) Z_NO_FLUSH)
    as [[t' zr2] ask2] eqn:EX2.
  destruct (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) as [[s0m zr0] ask0] eqn:EX0.
  cbn [snd] in ASK0. subst ask0.
  assert (ZC2 : InflateInvCall.zcall_ok (InflateIeqApi.zc_dt (izc i inb (zlen w)) (dt_of jdt))).
  { unfold InflateInvCall.zcall_ok. unfold izc, InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
    split; [unfold zlength; rewrite length_map; clear - HN; unfold zlen in HN; lia|].
    split; [clear - HW; lia|]. split; [exact TIN|]. split; [exact TOUT|]. split; [exact ADL| exact DTR]. }
  destruct (IInflPostU.model_R (ii_x i) t (izc i inb (zlen w)) (dt_of jdt) s0m zr0 (Some n) t' zr2 ask2
              (proj1 SMx) (proj1 (proj2 SMx)) SQ ZC2 EX0 EX2) as (_ & _ & _ & EA & _ & _).
  assert (HAW : snd (inflate_p ivar_ref None t (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                       (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt))) Z_NO_FLUSH) = Some n)
    by (rewrite EX2, EA; reflexivity).
  assert (EWA : win_addr_u addr i = 0) by (unfold win_addr_u; rewrite EW0; reflexivity).
  destruct (stageW F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              m S (addr (ii_s i)) (win_addr_u addr i) ni no lo t (ii_z i) inb w jdt n
              SAt UT WT LT IZ ZDT DTR MSGR ADL TIN TOUT SRC WIN STK WZH HW HN LO0 LOSP' SP16 NI16 NIB
              NO0 NOB NOI NOSP NIO SNO ANO WNO SNI ANI WNI SLO A16 ALO WLO NII SP47 ICT BSV HAW)
    as (R1 & m1 & nout1 & RW & RUNE & Q10 & Q1 & Q2 & Q3 & Q4 & QK & NOUT1 & FMOD1 & W0 & TW & NPW).
  (* the ask is a positive uInt *)
  assert (NR : 0 < n < 2 ^ 32).
  { pose proof (InflateWinLenSR.inflate_p_ask_range ivar_ref None t _ Z_NO_FLUSH n HAW) as NR0.
    pose proof TW as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.
    destruct T as (_ & _ & _ & _ & _ & _ & _ & Esz & W8x & _).
    assert (PW8 : 0 < 2 ^ is_wbits sx) by (apply Z.pow_pos_nonneg; clear - W8x; lia).
    clear - NR0 Esz PW8. lia. }
  (* the prefix's memory, env, frame and kept intervals *)
  destruct (GzIL.MemRun.msteps_mem DUImg.psegs _ _ RUNE MI) as (MI1 & WM1). cbn [ms_mem] in MI1, WM1.
  destruct FMOD1 as (FM1 & GR1).
  assert (RG0 : 0 <= sp_ - 464 /\ 0 <= S < 2 ^ 64 /\ 0 <= no < 2 ^ 64 /\ 0 <= addr (ii_s i) < 2 ^ 64).
  { destruct PP as (PP0 & _). split; [clear - LO0 LOSP'; lia|]. split; [clear - PP0 P47; lia|].
    split; [clear - NO0 NOB HW; lia|]. clear - LO0 LOSP' RSP A16' ALO; lia. }
  destruct RG0 as (RG1 & RG2 & RG3 & RG4).
  assert (MUr1 : munch (Wr sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no (zlen w)) m m1).
  { intros x Hx. apply FM1. apply (out_rs x sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no nout1 (zlen w));
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| exact WR64| clear - NOUT1; lia| exact Hx]. }
  assert (MU1' : munch ((lo, sp_) :: fp_of addr (O ++ iblocks i) ++ [(no, no + zlen w)]) m m1).
  { apply (munch_own m m1 (O ++ iblocks i) lo sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no (zlen w) MUr1 LOSP).
    - exists ls, hs. split; [exact HsIn|]. split; [exact Ls1| exact Ls2].
    - pose proof (fp_ib_in _ _ _ (in_or_app O (iblocks i) _ (or_intror INS))) as X0. unfold SIZEOF_inflate_state in X0. exact X0.
    - intros HW0. exfalso. exact (HW0 EWA). }
  assert (CLX' : X = [] \/ client c st sp no (zlen w)) by (destruct CLX as [E|(CL & _)]; [left; exact E| right; exact CL]).
  destruct (MgU.GzIL.PostG.own_or_client DUImg.psegs addr env frame client L_mi L_own L_cw L_trans L_mono c st m m1 (O ++ iblocks i)
              sp tp lo X no (zlen w) ENV DST CLX' MU1' WM1 MI1) as (ENV1 & FR1).
  assert (KXF : forall k1 k2 x, In (k1, k2) Kx -> k1 <= x < k2 ->
            (x < lo \/ sp_ <= x) /\ ~ (S <= x < S + 112) /\ ~ (no <= x < no + zlen w)
            /\ ~ (addr (ii_s i) <= x < addr (ii_s i) + 7176)
            /\ (win_addr_u addr i <> 0 -> ~ (win_addr_u addr i <= x < win_addr_u addr i + 2 ^ is_wbits t))).
  { intros k1 k2 x Hk Hkx.
    pose proof DJK as DJK0. unfold disj_all in DJK0. rewrite Forall_forall in DJK0. pose proof (DJK0 _ Hk) as Dk.
    cbn [fst snd] in Dk.
    pose proof (disjoint_outside _ k1 (k2 - k1) x Dk ltac:(clear - Hkx; lia)) as Ok.
    unfold MgU.GzR.GzReadCallsG.istate_fp, ZSTREAM_PUB, ZSTREAM_SIZE in Ok. cbn [outside] in Ok.
    destruct Ok as (Ok1 & Ok2 & Ok3 & Ok4).
    pose proof KX as KX0. unfold kx_off in KX0. rewrite Forall_forall in KX0. pose proof (KX0 _ Hk) as Kk.
    split.
    { destruct Kk as [OWk|SPk].
      - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWk)
          as (lk & hk & _ & K1 & K2 & _ & _ & K5 & _). cbn [fst snd] in K1, K2.
        left. clear - K2 K5 Hkx. lia.
      - right. cbn [fst] in SPk. clear - SPk Hkx. lia. }
    split; [clear - Ok1 Ok3; lia|]. split; [exact Ok2|].
    split.
    { pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ INS) Ok4) as N. unfold SIZEOF_inflate_state in N. exact N. }
    intros HW0. exfalso. exact (HW0 EWA). }
  pose proof (keeps_wr m m1 Kx lo sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no (zlen w) MUr1 WM1 LOSP KXF)
    as KP1.
  (* push to updatewindow's frame *)
  assert (E1 : bv_unsigned (wz (sp_ - FlInf6u.FL_ZWD)) = sp_ - 320).
  { unfold FlInf6u.FL_ZWD. apply uwz. clear - LO0 LOSP' RSP. lia. }
  pose proof (L_push c st m1 m1 (O ++ iblocks i) sp (wz (sp_ - FlInf6u.FL_ZWD)) tp lo ENV1
                ltac:(rewrite E1; clear - LOSP'; lia) (fun x _ => eq_refl) (fun x H => H) MI1) as ENVp.
  (* the state at malloc's entry *)
  pose proof (GzIL.RegsFull.msteps_full DUImg.psegs _ _ RUNE
                (GzIL.RegsFull.rfull_mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)) as HF.
  cbn [ms_regs MS] in HF. unfold GzIL.RegsFull.rfull, GzIL.RegsFull.canon in HF.
  rewrite HF in RUNE. rewrite Q1, Q2, Q3, Q4, Q10 in RUNE.
  match type of RUNE with OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec.msteps _ _ ?ms1 =>
    eapply implM_evt with (P := fun x => x = ms1); [exists ms1; split; [exact RUNE| reflexivity]|] end.
  intros ms1 ->.
  eapply implM_bind.
  { eapply (MALLOC (O ++ iblocks i) n NR).
    - exact ENVp.
    - reflexivity.
    - rewrite E1. clear - LOSPM. lia.
    - rewrite E1. clear - SP16. lia.
    - exact FC0. }
  intros r st2 ms2 HP. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2
                  & -> & FC2 & ENV2 & FR2 & KP2 & RM).
  (* malloc's memory, m1 -> m2: the frame above its sp, the owned blocks, the output *)
  assert (SP1 : bv_unsigned (wz (sp_ - FlInf6u.FL_ZWD)) <= sp_) by (rewrite E1; clear; lia).
  assert (ABV : forall x : word, sp_ - 320 <= bv_unsigned x -> m2 x = m1 x).
  { intros x Hx. apply (L_above c st st2 m1 m2 (wz (sp_ - FlInf6u.FL_ZWD)) [] x FR2); [rewrite E1; exact Hx| exact I]. }
  assert (OWN12 : forall a b, owned_in addr (O ++ iblocks i) [(a, b)] -> forall x : word, a <= bv_unsigned x < b -> m2 x = m1 x)
    by (intros a b OW; exact (own_keep (O ++ iblocks i) m1 m2 a b KP2 OW)).
  assert (OUT12 : forall x : word, no <= bv_unsigned x < no + zlen w -> m2 x = m1 x).
  { intros x Hx. destruct DST as [(EX & OW)|EX].
    - exact (OWN12 _ _ OW x Hx).
    - destruct CLX as [EX'|(CL & _ & _)]; [rewrite EX' in EX; discriminate|].
      apply (L_ckeep c st st2 m1 m2 (wz (sp_ - FlInf6u.FL_ZWD)) [] no (zlen w) x FR2); [| exact Hx| exact I].
      apply (L_csp c st sp); [exact CL| exact SP1]. }
  assert (S12 : forall x : word, S <= bv_unsigned x < S + 112 -> m2 x = m1 x).
  { intros x Hx. apply (fp_keep (O ++ iblocks i) m1 m2 ls hs KP2 HsIn x). clear - Hx Ls1 Ls2. lia. }
  assert (INA : In (addr (ii_s i), addr (ii_s i) + 7176) (fp_of addr (O ++ iblocks i))).
  { pose proof (fp_ib_in _ _ _ (in_or_app O (iblocks i) _ (or_intror INS))) as X0. unfold SIZEOF_inflate_state in X0. exact X0. }
  assert (A12 : forall x : word, addr (ii_s i) <= bv_unsigned x < addr (ii_s i) + 7176 -> m2 x = m1 x)
    by (exact (fp_keep (O ++ iblocks i) m1 m2 _ _ KP2 INA)).
  assert (I12 : forall x : word, ni <= bv_unsigned x < ni + zlen inb -> m2 x = m1 x) by (exact (OWN12 _ _ OWI)).
  (* the free stack below malloc's sp is mapped; the frame above it is stack again *)
  pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E1 in STK2.
  assert (MAP2 : forall a : word, sp_ - 1024 <= bv_unsigned a < sp_ - 320 -> m2 a <> None).
  { intros a Ha E. destruct STK2 as (_ & _ & ST).
    destruct (ST (bv_unsigned a) ltac:(clear - Ha LOSP'; lia)) as (WV & _).
    apply WV. unfold wa. rewrite Z_to_bv_bv_unsigned.
    exact (eq_trans (DUImg.ref_wview_overlay m2 a ltac:(clear - Ha LO0 LOSP'; lia)) E). }
  pose proof (L_stk _ _ _ _ _ _ _ ENV1) as STK1.
  destruct (stk_split DUImg.psegs m1 lo (sp_ - 320) sp_ STK1 ltac:(clear - LOSP'; lia)) as (_ & STK1u).
  assert (STKu2 : stk DUImg.psegs m2 (sp_ - 320) sp_).
  { apply (stk_eq m1 m2 _ _ STK1u). intros x Hx. apply ABV. rewrite wa_unsigned by (clear - Hx RSP LOSP' LO0; lia). clear - Hx; lia. }
  (* env back at sp, the frame, the kept intervals, the regions *)
  assert (ENV3 : env c st2 m2 (match r with Some pw => (pw, n) :: O ++ iblocks i | None => O ++ iblocks i end) sp tp lo).
  { apply (L_pop c st2 m2 _ sp (wz (sp_ - FlInf6u.FL_ZWD)) tp lo st m (O ++ iblocks i) ENV2 ENV SP1).
    rewrite E1. exact STKu2. }
  assert (FR3 : frame c st st2 m m2 sp X).
  { apply (L_trans c st st st2 m m1 m2 sp X FR1).
    apply (L_mono c st st2 m1 m2 sp (wz (sp_ - FlInf6u.FL_ZWD)) [] X FR2 SP1). intros x _. exact I. }
  assert (KP3 : keeps DUImg.psegs Kx m1 m2).
  { apply keeps_of_eq. intros x Hx.
    destruct (GzP.GzCall.not_outside_in Kx (bv_unsigned x) Hx) as (k1 & k2 & Hk & Hkx).
    pose proof KX as KX0. unfold kx_off in KX0. rewrite Forall_forall in KX0. destruct (KX0 _ Hk) as [OWk|SPk].
    - exact (OWN12 _ _ OWk x Hkx).
    - apply ABV. cbn [fst] in SPk. clear - SPk Hkx. lia. }
  assert (RGM : GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m2).
  { apply (RG_trans _ m m1 m2 (GzIL.InflPostR2U.RG_of _ m m1 GR1 WM1)). apply RG_eqpt. intros x Hx.
    destruct (GzP.GzCall.not_outside_in _ (bv_unsigned x) Hx) as (k1 & k2 & Hk & Hkx).
    cbn [In] in Hk. destruct Hk as [E|[E|[E|[]]]]; injection E as <- <-.
    - exact (S12 x Hkx).
    - exact (A12 x Hkx).
    - exact (OUT12 x Hkx). }
  assert (UNT1 : forall x, no + nout1 <= x < no + zlen w -> m2 (wa x) = m (wa x)).
  { intros x Hx.
    assert (BX : bv_unsigned (wa x) = x) by (apply wa_unsigned; clear - Hx NOUT1 NO0 NOB; lia).
    rewrite (OUT12 (wa x) ltac:(rewrite BX; clear - Hx NOUT1; lia)).
    apply FM1. unfold wa.
    apply (out_rs (wz x) sp_ S (addr (ii_s i)) (win_addr_u addr i) (2 ^ is_wbits t) no nout1 nout1);
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| exact WR64| clear; lia|].
    rewrite uwz by (clear - Hx NOUT1 NO0 NOB; lia).
    apply outside_Wr_intro.
    - clear - Hx NOSP LOSP' NOUT1. lia.
    - clear - Hx SNO NOUT1. lia.
    - clear - Hx. lia.
    - clear - Hx ANO NOUT1. lia.
    - intros HW0. exfalso. exact (HW0 EWA). }
  assert (LNI2 : zlength (map (fun v => v mod 256) inb) = zlen inb) by (unfold zlength, zlen; rewrite length_map; reflexivity).
  assert (GS : bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 2) = sp_) by reflexivity.
  rewrite EWA in SAt, TW.
  (* back at updatewindow (FL_A_ZB) *)
  rewrite ret_pc_even by (unfold FlInf6u.FL_A_ZB; lia).
  apply HK. unfold PMF.
  exists t, jdt, RW. eexists. exists F2, fc2, m2, nout1.
  split; [exact SQ|]. split; [exact SAt|]. split; [exact UT|]. split; [exact WT|]. split; [exact DTR|].
  split; [exact HAW|]. split; [reflexivity|]. split; [apply GzIL.RegsFull.rfull_mkR|]. split; [exact FC2|].
  split; [transitivity b0; [reflexivity| destruct r as [pw|]; [exact (proj1 RM)| exact RM]]|].
  split; [reflexivity|].
  split.
  { intros rg Hrg. rewrite <- (QK rg Hrg). unfold FlGen6u.FL_KEEP in Hrg. cbn [In] in Hrg.
    repeat (destruct Hrg as [<-|Hrg]; [first [reflexivity | symmetry; exact Q3 | symmetry; exact Q4]|]). destruct Hrg. }
  split.
  { refine (ICall6.twf_local _ _ _ _ _ _ _ _ _ _ _ m1 m2 _ _ TW).
    - intros a Ha. rewrite GS in Ha. unfold FlInf6u.FL_ZWD, FlGen6u.FL_ISTATE_N in Ha.
      change (FlGen6u.ip_p (FlGen6u.IP S (addr (ii_s i)) 0)) with (addr (ii_s i)) in Ha.
      change (FlGen6u.ip_strm (FlGen6u.IP S (addr (ii_s i)) 0)) with S in Ha.
      change (zc_avail_out (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt)))) with (zlen w) in Ha.
      change (zc_input (mkZCall (map (fun v => v mod 256) inb) (zlen w)
                (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jdt)))) with (map (fun v => v mod 256) inb) in Ha.
      rewrite LNI2 in Ha.
      destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
      + apply ABV. clear - Ha. lia.
      + exact (A12 a Ha).
      + exact (S12 a Ha).
      + exact (OUT12 a Ha).
      + exact (I12 a Ha).
    - intros a Ha. rewrite GS in Ha. unfold FlGen6u.FL_FRA, FlInf6u.FL_ZWD in Ha. exact (MAP2 a Ha). }
  split; [exact ENV3|]. split; [exact FR3|]. split; [exact (GzP.GzCall.keeps_trans DUImg.psegs Kx m m1 m2 KP1 KP3)|].
  split; [exact (L_mi _ _ _ _ _ _ _ ENV2)|]. split; [exact RGM|]. split; [exact NOUT1|]. split; [exact UNT1|].
  split; [exact NPW|].
  destruct r as [pw|]; [exact (proj2 RM)| exact I].
Qed.


Lemma case_G_rest : forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
    (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (st : St) (lo : Z) (n : Z) (pg : ptr) (st2 : St) (ms2 : machine_state),
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  MgU.GzR.GzReadCallsG.dst_ok addr (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: MgU.GzR.GzReadCallsG.istate_fp addr iblocks S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  env c st m (O ++ iblocks i) sp tp lo ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  zriUI addr m S i -> bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) ->
  owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)] ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb) ->
  kx_off addr (O ++ iblocks i) sp Kx -> (X = [] \/ (client c st sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)) ->
  lo <= bv_unsigned sp - 1024 -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ii_w i = None ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) = Some n ->
  PMF S ni no i inb w n c st m O sp tp lo X Kx
    (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    (Some pg) st2 ms2 ->
  implM DUImg.psegs (mbind (gfresh gops pg n) (fun jw => mret (ifin i (Some pg)
                 (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH))))) st2
    (gz_post DUImg.psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m lo X Kx
       (fun r => O ++ iblocks (fst (fst (fst (fst r))))) (RPOST O S ni no i inb w))
    ms2.
Proof.
  intros O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c st lo n pg st2 ms2 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX LOSP SP16 FC0 EW0 ASK0 HPM.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LO0.
  pose proof (L_sp47 _ _ _ _ _ _ _ ENV) as SP47.
  destruct (stageA O S ni i m c st sp tp lo inb ENV ZRI OWI) as (t & SQ & SAt & UT & WT & LT & NI16).
  pose proof ZRI as ((SMx & _) & WN0 & WB0).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & WR & APs & IV).
  destruct (pre_zs m S ni (zlen inb) no (zlen w) p1 p2 (ii_z i) (addr (ii_s i)) ZH ZP) as (jdt & IZ & ZDT & DTR & MSGR & ZRG).
  destruct ZRG as (ADL & TIN & TOUT).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WLs & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  set (sp_ := bv_unsigned sp) in *.
  (* the state's blocks *)
  assert (INS : In (ii_s i, SIZEOF_inflate_state) (iblocks i)) by (left; reflexivity).
  destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
              ltac:(apply in_or_app; right; exact INS)) as (A16' & A16 & ALO & AIMG).
  unfold SIZEOF_inflate_state in ALO, AIMG.
  assert (WFACT : win_addr_u addr i <> 0 -> exists pw, ii_w i = Some pw /\ addr pw = win_addr_u addr i
                    /\ win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo
                    /\ arr_len (is_window (ii_x i)) = 2 ^ is_wbits t).
  { intros HW0. destruct (win_some i HW0) as (pw & EIW & EPW).
    destruct (WI HW0) as (Wb & WL & _ & _).
    assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
    destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
                ltac:(apply in_or_app; right; exact INW)) as (_ & W16 & WLO & _).
    rewrite <- WLs, WL in WLO. rewrite EPW in W16, WLO.
    exists pw. split; [exact EIW|]. split; [exact EPW|]. split; [exact W16|]. split; [exact WLO|]. rewrite <- WLs. exact WL. }
  assert (WR64 : 0 <= win_addr_u addr i < 2 ^ 64).
  { destruct (Z.eq_dec (win_addr_u addr i) 0) as [E|E]; [rewrite E; clear; lia|].
    destruct (WI E) as (Wb & WL & (Wp0 & _) & W47). rewrite WL in W47.
    pose proof (Z.pow_pos_nonneg 2 (is_wbits t) ltac:(clear; lia) ltac:(clear - Wb; lia)) as P2.
    clear - Wp0 W47 P2. lia. }
  (* the output window *)
  assert (OUTF : 0 < no /\ no + zlen w < 2 ^ 63 /\ (no + zlen w <= 0x10000 \/ 0x62000 <= no) /\ (sp_ <= no \/ no + zlen w <= lo)).
  { destruct DST as [(EX & OW)|EX].
    - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OW)
        as (lo' & hi' & _ & L1 & L2 & L3 & _ & L5 & L6).
      clear - L1 L2 L3 L5 L6 LOSP SP47 HW. split; [lia|]. split; [lia|]. split; [lia| right; lia].
    - destruct CLX as [EX'|(CL & N0 & N63)]; [rewrite EX' in EX; discriminate|].
      split; [exact N0|]. split; [exact N63|]. split; [apply XIMG; rewrite EX; discriminate|].
      destruct (L_cstk _ _ _ _ _ _ _ _ _ ENV CL) as [L|L]; [right; exact L| left; exact L]. }
  destruct OUTF as (NO0 & NOB & NOI & NOSP).
  (* the input *)
  destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWI)
    as (li & hi & _ & I1 & I2 & I3 & _ & I5 & I6).
  assert (NIB : ni + zlen inb <= lo) by (clear - I2 I5; lia).
  assert (NII : ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) by (clear - I1 I2 I6; lia).
  (* P4c's BSV: binv_saved on the twin *)
  assert (BSV : InflateInv.binv_saved t).
  { destruct SMx as ((_ & SIx & BSx & _) & _ & _ & _). exact (GzIL.TwinB.binv_saved_SEQ (ii_x i) t BSx SIx SQ). }
  (* the stream *)
  pose proof OWS as OWS0. unfold owned_in in OWS0. apply Forall_cons_iff in OWS0. destruct OWS0 as [(ls & hs & HsIn & Ls1 & Ls2) _].
  cbn [fst snd] in Ls1, Ls2. unfold ZSTREAM_SIZE in Ls2.
  destruct (fp_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo ls hs ENV HsIn) as (_ & _ & Ls3 & _).
  assert (SLO : S + 112 <= lo) by (clear - Ls2 Ls3; lia).
  (* apart from the stream and the blocks *)
  destruct (disj_ib i S no (zlen w) DJO) as (SNO & ANO & WNO0).
  destruct (disj_ib i S ni (zlen inb) DJI) as (SNI & ANI & WNI0).
  assert (WNO : win_addr_u addr i <> 0 -> no + zlen w <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= no).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNO0 pw EIW). }
  assert (WNI : win_addr_u addr i <> 0 -> ni + zlen inb <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= ni).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNI0 pw EIW). }
  assert (WLO : win_addr_u addr i <> 0 -> win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo).
  { intros HW0. destruct (WFACT HW0) as (pw & _ & _ & W16 & WL2 & _). split; [exact W16| exact WL2]. }
  assert (WZH : wr_at DUImg.psegs m S 48).
  { apply (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.SysStep.rw_cells_wr_at DUImg.psegs m S _ 48 ZH).
    rewrite zs_head_size. unfold ZSTREAM_PUB. clear. cbn. lia. }
  pose proof (GzIL.RodU.rod6_of_mem_inv_u m MI) as ICT.
  assert (LOSP' : lo + 1024 <= sp_) by (clear - LOSP; lia).
  (* the twin's run and the model's *)
  (* what PMF carries at the granted block *)
  destruct HPM as (tt & jj & RW & R2 & F2 & fc2 & m2 & nout1 & SQ2 & SAt2 & UT2 & WT2 & DTR2 & HAW2 & -> & RF2 & FC2
                   & P10 & P2 & RK & TW2 & ENV2 & FR2 & KP2 & MI2 & RGm2 & NOUT1 & UNT1 & NPW & MR).
  destruct MR as (PW0 & PW63 & WRW & (bs & LBS & BYT) & DISJ).
  (* the model learns the block's bytes *)
  eapply implM_bind.
  { apply (FRESH pg n st2 (fun jw' st' ms' => st' = st2 /\ ms' = MS R2 F2 (wz FlInf6u.FL_A_ZB) fc2 None m2 (seg_rom DUImg.psegs))
             _ (map (fun b : byte => bv_unsigned b) bs)).
    - cbn [ms_mem]. rewrite gz_bytes_unsigned. exact BYT.
    - unfold zlen. rewrite length_map. exact LBS.
    - apply Forall_forall. intros c0 Hc. apply in_map_iff in Hc. destruct Hc as (b0 & <- & _).
      pose proof (bv_unsigned_in_range 8 b0) as Hb. unfold bv_modulus in Hb. exact Hb.
    - split; reflexivity. }
  intros jw st3 ms3 (-> & ->). cbv beta.
  assert (RG0 : 0 <= sp_ - 464 /\ 0 <= S < 2 ^ 64 /\ 0 <= no < 2 ^ 64 /\ 0 <= addr (ii_s i) < 2 ^ 64).
  { destruct PP as (PP0 & _). split; [clear - LO0 LOSP'; lia|]. split; [clear - PP0 P47; lia|].
    split; [clear - NO0 NOB HW; lia|]. clear - LO0 LOSP' RSP A16' ALO; lia. }
  destruct RG0 as (RG1 & RG2 & RG3 & RG4).
  (* malloc's block: placed, and apart from everything the call touches *)
  destruct (block_facts addr env L_heap L_img L_al L_pos c st2 m2 _ sp tp lo pg n ENV2 (or_introl eq_refl))
    as (PB16 & PBA & PBLO & PBIMG).
  assert (DJP : forall a b, In (a, b) (fp_of addr (O ++ iblocks i)) -> addr pg + n <= a \/ b <= addr pg).
  { intros a b Hab. rewrite Forall_forall in DISJ. exact (DISJ _ Hab). }
  assert (DJO2 : forall a b, owned_in addr (O ++ iblocks i) [(a, b)] -> addr pg + n <= a \/ b <= addr pg).
  { intros a b OW. unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(l' & h' & Hin & L1 & L2) _].
    cbn [fst snd] in L1, L2. destruct (DJP _ _ Hin) as [D|D]; [left | right]; clear - D L1 L2; lia. }
  assert (INA : In (addr (ii_s i), addr (ii_s i) + 7176) (fp_of addr (O ++ iblocks i))).
  { pose proof (fp_ib_in _ _ _ (in_or_app O (iblocks i) _ (or_intror INS))) as X0. unfold SIZEOF_inflate_state in X0. exact X0. }
  assert (APS : S + 112 <= addr pg \/ addr pg + n <= S).
  { destruct (DJP _ _ HsIn) as [D|D]; clear - D Ls1 Ls2; lia. }
  assert (APA : addr (ii_s i) + 7176 <= addr pg \/ addr pg + n <= addr (ii_s i)).
  { destruct (DJP _ _ INA) as [D|D]; clear - D; lia. }
  assert (PNI : addr pg + n <= ni \/ ni + zlen inb <= addr pg) by exact (DJO2 _ _ OWI).
  assert (PNO : addr pg + n <= no \/ no + zlen w <= addr pg).
  { destruct DST as [(EX & OW)|EX].
    - exact (DJO2 _ _ OW).
    - destruct CLX as [EX'|(CL & _ & _)]; [rewrite EX' in EX; discriminate|].
      pose proof (L_cframe c st st2 m m2 sp X no (zlen w) FR2 CL) as CL2.
      pose proof (L_csep c st2 m2 _ sp tp lo no (zlen w) ENV2 CL2) as SEP. cbn [fp_of map] in SEP.
      apply Forall_cons_iff in SEP. destruct SEP as (SEP & _). cbn [fst snd] in SEP. clear - SEP. lia. }
  assert (NR : 0 < n < 2 ^ 32).
  { pose proof (InflateWinLenSR.inflate_p_ask_range ivar_ref None tt _ Z_NO_FLUSH n HAW2) as NR0.
    pose proof TW2 as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.
    destruct T as (_ & _ & _ & _ & _ & _ & _ & Esz & W8x & _).
    assert (PW8 : 0 < 2 ^ is_wbits sx) by (apply Z.pow_pos_nonneg; clear - W8x; lia).
    clear - NR0 Esz PW8. lia. }
  assert (BW : ExSmallIface.blk_okz DUImg.psegs m2 FlGen6u.FL_IMG_TOP lo (addr pg) n).
  { unfold ExSmallIface.blk_okz, FlGen6u.FL_IMG_TOP.
    split; [exact PBA|]. split; [exact PW0|]. split; [exact PBLO|]. split; [clear - PBIMG; lia|].
    exact (pre_sok m2 (addr pg) n WRW ltac:(clear - NR; lia)). }
  pose proof APs as (APSA & _). unfold IS_SIZE_S in APSA. change ISLayout.isl_SIZE with 7176 in APSA.
  assert (APG : ExSmallIface.all_apart [(addr pg, n); (sp_ - 1024, 1024); (S, 112); (no, zlen w); (ni, zlen inb);
                                        (addr (ii_s i), 7176)]).
  { cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all]. unfold ExSmallIface.apart.
    repeat split; first [exact APSA | clear - PBLO LOSP' SLO NOSP NIB ALO SNO SNI NIO ANO ANI APS APA PNO PNI; lia]. }
  (* updatewindow's resume to inflate's return *)
  destruct (stageG F2 fc2 R2 RW ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              m2 S (addr (ii_s i)) ni no lo tt (ii_z i) inb w jj (addr pg) n
              TW2 RK RF2 P10 P2 LOSP' SP47 (GzIL.RodU.rod6_of_mem_inv_u m2 MI2) BW APG)
    as (R' & m3 & nout3 & g & RUN3 & A10 & NOUT3 & FMOD3 & EN & CONS & IR' & ZS' & HLD' & DT').
  destruct (GzIL.MemRun.msteps_mem DUImg.psegs _ _ RUN3 MI2) as (MI3 & WM3). cbn [ms_mem] in MI3, WM3.
  destruct FMOD3 as (FM3 & GR3).
  assert (MUr3 : munch (Wr sp_ S (addr (ii_s i)) (addr pg) n no (zlen w)) m2 m3).
  { intros x Hx. apply FM3. apply (out_rs x sp_ S (addr (ii_s i)) (addr pg) n no nout3 (zlen w));
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| clear - PW0 PW63 NR; lia| clear - NOUT3; lia| exact Hx]. }
  assert (MU3' : munch ((lo, sp_) :: fp_of addr ((pg, n) :: O ++ iblocks i) ++ [(no, no + zlen w)]) m2 m3).
  { apply (munch_own m2 m3 ((pg, n) :: O ++ iblocks i) lo sp_ S (addr (ii_s i)) (addr pg) n no (zlen w) MUr3 LOSP).
    - exists ls, hs. split; [right; exact HsIn|]. split; [exact Ls1| exact Ls2].
    - right. exact INA.
    - intros _. left. reflexivity. }
  assert (DST2 : MgU.GzR.GzReadCallsG.dst_ok addr ((pg, n) :: O ++ iblocks i) X no (zlen w)).
  { destruct DST as [(EX & OW)|EX]; [left; split; [exact EX|] | right; exact EX].
    unfold owned_in in OW |- *. eapply Forall_impl; [| exact OW].
    intros iv (l' & h' & Hin & L1 & L2). exists l', h'. split; [right; exact Hin| split; assumption]. }
  assert (CLX2 : X = [] \/ client c st2 sp no (zlen w)).
  { destruct CLX as [E|(CL & _)]; [left; exact E| right; exact (L_cframe c st st2 m m2 sp X no (zlen w) FR2 CL)]. }
  destruct (MgU.GzIL.PostG.own_or_client DUImg.psegs addr env frame client L_mi L_own L_cw L_trans L_mono c st2 m2 m3
              ((pg, n) :: O ++ iblocks i) sp tp lo X no (zlen w) ENV2 DST2 CLX2 MU3' WM3 MI3) as (ENV3 & FR3).
  assert (KXF3 : forall k1 k2 x, In (k1, k2) Kx -> k1 <= x < k2 ->
            (x < lo \/ sp_ <= x) /\ ~ (S <= x < S + 112) /\ ~ (no <= x < no + zlen w)
            /\ ~ (addr (ii_s i) <= x < addr (ii_s i) + 7176)
            /\ (addr pg <> 0 -> ~ (addr pg <= x < addr pg + n))).
  { intros k1 k2 x Hk Hkx.
    pose proof DJK as DJK0. unfold disj_all in DJK0. rewrite Forall_forall in DJK0. pose proof (DJK0 _ Hk) as Dk.
    cbn [fst snd] in Dk.
    pose proof (disjoint_outside _ k1 (k2 - k1) x Dk ltac:(clear - Hkx; lia)) as Ok.
    unfold MgU.GzR.GzReadCallsG.istate_fp, ZSTREAM_PUB, ZSTREAM_SIZE in Ok. cbn [outside] in Ok.
    destruct Ok as (Ok1 & Ok2 & Ok3 & Ok4).
    pose proof KX as KX0. unfold kx_off in KX0. rewrite Forall_forall in KX0. pose proof (KX0 _ Hk) as Kk.
    split.
    { destruct Kk as [OWk|SPk].
      - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWk)
          as (lk & hk & _ & K1 & K2 & _ & _ & K5 & _). cbn [fst snd] in K1, K2.
        left. clear - K2 K5 Hkx. lia.
      - right. cbn [fst] in SPk. clear - SPk Hkx. lia. }
    split; [clear - Ok1 Ok3; lia|]. split; [exact Ok2|].
    split.
    { pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ INS) Ok4) as N. unfold SIZEOF_inflate_state in N. exact N. }
    intros _. destruct Kk as [OWk|SPk].
    - pose proof (DJO2 _ _ OWk) as D. clear - D Hkx. lia.
    - cbn [fst] in SPk. clear - SPk Hkx PBLO LOSP. lia. }
  pose proof (keeps_wr m2 m3 Kx lo sp_ S (addr (ii_s i)) (addr pg) n no (zlen w) MUr3 WM3 LOSP KXF3) as KP3.
  assert (RGm3 : GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m3)
    by exact (RG_trans _ m m2 m3 RGm2 (GzIL.InflPostR2U.RG_of _ m2 m3 GR3 WM3)).
  (* the final output's length is the prefix's put *)
  destruct NPW as (sxp & cxp & rxp & EQLp & PUTp).
  pose proof TW2 as (sp0' & sx' & cx' & rx' & pd' & T'). cbv zeta in T'. destruct T' as (_ & Hchk & _).
  pose proof (InflateWinLenSR.inflate_p_out_len ivar_ref (Some (IB_WINDOW, g)) tt _ Z_NO_FLUSH sxp cxp rxp Hchk EQLp) as OL3.
  assert (NE : nout3 = nout1) by (rewrite EN, OL3, PUTp; clear - NOUT1; lia).
  assert (UNT3 : forall x, no + nout3 <= x < no + zlen w -> m3 (wa x) = m (wa x)).
  { intros x Hx. rewrite <- (UNT1 x ltac:(rewrite <- NE; exact Hx)).
    apply FM3. unfold wa.
    apply (out_rs (wz x) sp_ S (addr (ii_s i)) (addr pg) n no nout3 nout3);
      [exact RG1| exact (proj2 RSP)| exact RG2| exact RG3| exact RG4| clear - PW0 PW63 NR; lia| clear; lia|].
    rewrite uwz by (clear - Hx NOUT3 NO0 NOB; lia).
    apply outside_Wr_intro.
    - clear - Hx NOSP LOSP' NOUT3. lia.
    - clear - Hx SNO NOUT3. lia.
    - clear - Hx. lia.
    - clear - Hx ANO NOUT3. lia.
    - intros _. clear - Hx PNO NOUT3. lia. }
  assert (WRW3 : wr_at DUImg.psegs m3 (addr pg) n).
  { destruct WRW as (Wa & Wb & Wc). split; [exact Wa|]. split; [exact Wb|]. intros k Hk. apply WM3. exact (Wc k Hk). }
  assert (PWP : placedU (addr pg) n) by (unfold placedU, IMG_LO_U, IMG_HI_U; split; [exact PW0| clear - PBIMG; lia]).
  assert (PW47 : addr pg + n <= 2 ^ 47) by (clear - PBLO LOSP' SP47; lia).
  (* the model's post *)
  destruct (inflate_p ivar_ref (Some (IB_WINDOW, g)) tt (mkZCall (map (fun v => v mod 256) inb) (zlen w)
              (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jj))) Z_NO_FLUSH) as [[t' zr2] ask2] eqn:EX2w.
  try rewrite EX2w in A10. try rewrite EX2w in EN. try rewrite EX2w in CONS. try rewrite EX2w in IR'.
  try rewrite EX2w in ZS'. try rewrite EX2w in HLD'. try rewrite EX2w in DT'.
  cbn [fst snd] in A10, EN, CONS, IR', ZS', HLD', DT'.
  destruct (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH)
    as [[s0w zr0w] ask0w] eqn:EX0w.
  cbn [fst].
  pose proof (IInflPostU.postW addr m m3 S ni no i inb w jj tt p1 p2 nout3 pg n (jorc jw) g s0w zr0w ask0w t' zr2 ask2
                EW0 WB0 ASK0 EX0w EX2w SMx SQ2 SAt2 UT2 WT2 ZH WIN HW HN DTR2 RGm3 MI3 UNT3 PW0 PWP PW47 WRW3 APS APA
                EN IR' ZS' HLD') as PW.
  unfold ifin in PW. cbv beta iota zeta in PW.
  destruct PW as (ERC & RI & RR & CU & OL & ZH' & WOUT & BYT' & ZRI' & EIB & MSG').
  assert (ENVf : env c st2 m3 (O ++ iblocks (mkIState s0w (zr_strm zr0w) (ii_s i) (Some pg))) sp tp lo).
  { rewrite EIB, app_assoc.
    apply (L_perm c st2 m3 ((pg, n) :: O ++ iblocks i)); [apply Permutation_cons_append| exact ENV3]. }
  (* inflate returns *)
  apply implM_ret. eexists. split; [exact RUN3|].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact FC2|].
  split; [change (env c st2 m3 (O ++ iblocks (mkIState s0w (zr_strm zr0w) (ii_s i) (Some pg))) sp tp lo); exact ENVf|].
  split; [exact (L_trans c st st2 st2 m m2 m3 sp X FR2 FR3)|].
  split; [exact (GzP.GzCall.keeps_trans DUImg.psegs Kx m m2 m3 KP2 KP3)|].
  unfold RPOST, ifin. cbv beta iota zeta.
  split; [rewrite A10, ERC, gzw_wz; reflexivity|].
  split; [exact RI|]. split; [exact RR|]. split; [exact CU|]. split; [exact OL|]. split; [exact ZH'|].
  split; [exact WOUT|]. split; [exact BYT'|]. split; [exact ZRI'|].
  split; [| exact MSG'].
  exists [(pg, n)]. split; [exact EIB|].
  split; [split; [constructor| exact I]|].
  split; [constructor; [cbn [fst snd]; split; [exact PW0| exact PW63]| constructor]|].
  constructor; [exact DISJ| constructor].
Qed.

Lemma case_D_rest : forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
    (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (st : St) (lo : Z) (n : Z) (st2 : St) (ms2 : machine_state),
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  MgU.GzR.GzReadCallsG.dst_ok addr (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: MgU.GzR.GzReadCallsG.istate_fp addr iblocks S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  env c st m (O ++ iblocks i) sp tp lo ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  zriUI addr m S i -> bytes_at DUImg.psegs m ni (gz_bytes inb) -> u8arr DUImg.psegs m no (gz_bytes w) ->
  owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)] ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb) ->
  kx_off addr (O ++ iblocks i) sp Kx -> (X = [] \/ (client c st sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)) ->
  lo <= bv_unsigned sp - 1024 -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ii_w i = None ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) = Some n ->
  PMF S ni no i inb w n c st m O sp tp lo X Kx
    (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    None st2 ms2 ->
  implM DUImg.psegs (mret (ifin i None (inflate_den ivar_ref (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH))) st2
    (gz_post DUImg.psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m lo X Kx
       (fun r => O ++ iblocks (fst (fst (fst (fst r))))) (RPOST O S ni no i inb w))
    ms2.
Proof.
  intros O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c st lo n st2 ms2 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX LOSP SP16 FC0 EW0 ASK0 HPM.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LO0.
  pose proof (L_sp47 _ _ _ _ _ _ _ ENV) as SP47.
  destruct (stageA O S ni i m c st sp tp lo inb ENV ZRI OWI) as (t & SQ & SAt & UT & WT & LT & NI16).
  pose proof ZRI as ((SMx & _) & WN0 & WB0).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & WR & APs & IV).
  destruct (pre_zs m S ni (zlen inb) no (zlen w) p1 p2 (ii_z i) (addr (ii_s i)) ZH ZP) as (jdt & IZ & ZDT & DTR & MSGR & ZRG).
  destruct ZRG as (ADL & TIN & TOUT).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WLs & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  set (sp_ := bv_unsigned sp) in *.
  (* the state's blocks *)
  assert (INS : In (ii_s i, SIZEOF_inflate_state) (iblocks i)) by (left; reflexivity).
  destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
              ltac:(apply in_or_app; right; exact INS)) as (A16' & A16 & ALO & AIMG).
  unfold SIZEOF_inflate_state in ALO, AIMG.
  assert (WFACT : win_addr_u addr i <> 0 -> exists pw, ii_w i = Some pw /\ addr pw = win_addr_u addr i
                    /\ win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo
                    /\ arr_len (is_window (ii_x i)) = 2 ^ is_wbits t).
  { intros HW0. destruct (win_some i HW0) as (pw & EIW & EPW).
    destruct (WI HW0) as (Wb & WL & _ & _).
    assert (INW : In (pw, arr_len (is_window (ii_x i))) (iblocks i)) by (rewrite (iblocks_some i pw EIW); right; left; reflexivity).
    destruct (block_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV
                ltac:(apply in_or_app; right; exact INW)) as (_ & W16 & WLO & _).
    rewrite <- WLs, WL in WLO. rewrite EPW in W16, WLO.
    exists pw. split; [exact EIW|]. split; [exact EPW|]. split; [exact W16|]. split; [exact WLO|]. rewrite <- WLs. exact WL. }
  assert (WR64 : 0 <= win_addr_u addr i < 2 ^ 64).
  { destruct (Z.eq_dec (win_addr_u addr i) 0) as [E|E]; [rewrite E; clear; lia|].
    destruct (WI E) as (Wb & WL & (Wp0 & _) & W47). rewrite WL in W47.
    pose proof (Z.pow_pos_nonneg 2 (is_wbits t) ltac:(clear; lia) ltac:(clear - Wb; lia)) as P2.
    clear - Wp0 W47 P2. lia. }
  (* the output window *)
  assert (OUTF : 0 < no /\ no + zlen w < 2 ^ 63 /\ (no + zlen w <= 0x10000 \/ 0x62000 <= no) /\ (sp_ <= no \/ no + zlen w <= lo)).
  { destruct DST as [(EX & OW)|EX].
    - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OW)
        as (lo' & hi' & _ & L1 & L2 & L3 & _ & L5 & L6).
      clear - L1 L2 L3 L5 L6 LOSP SP47 HW. split; [lia|]. split; [lia|]. split; [lia| right; lia].
    - destruct CLX as [EX'|(CL & N0 & N63)]; [rewrite EX' in EX; discriminate|].
      split; [exact N0|]. split; [exact N63|]. split; [apply XIMG; rewrite EX; discriminate|].
      destruct (L_cstk _ _ _ _ _ _ _ _ _ ENV CL) as [L|L]; [right; exact L| left; exact L]. }
  destruct OUTF as (NO0 & NOB & NOI & NOSP).
  (* the input *)
  destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWI)
    as (li & hi & _ & I1 & I2 & I3 & _ & I5 & I6).
  assert (NIB : ni + zlen inb <= lo) by (clear - I2 I5; lia).
  assert (NII : ni + zlen inb <= 0x10000 \/ 0x62000 <= ni) by (clear - I1 I2 I6; lia).
  (* P4c's BSV: binv_saved on the twin *)
  assert (BSV : InflateInv.binv_saved t).
  { destruct SMx as ((_ & SIx & BSx & _) & _ & _ & _). exact (GzIL.TwinB.binv_saved_SEQ (ii_x i) t BSx SIx SQ). }
  (* the stream *)
  pose proof OWS as OWS0. unfold owned_in in OWS0. apply Forall_cons_iff in OWS0. destruct OWS0 as [(ls & hs & HsIn & Ls1 & Ls2) _].
  cbn [fst snd] in Ls1, Ls2. unfold ZSTREAM_SIZE in Ls2.
  destruct (fp_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo ls hs ENV HsIn) as (_ & _ & Ls3 & _).
  assert (SLO : S + 112 <= lo) by (clear - Ls2 Ls3; lia).
  (* apart from the stream and the blocks *)
  destruct (disj_ib i S no (zlen w) DJO) as (SNO & ANO & WNO0).
  destruct (disj_ib i S ni (zlen inb) DJI) as (SNI & ANI & WNI0).
  assert (WNO : win_addr_u addr i <> 0 -> no + zlen w <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= no).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNO0 pw EIW). }
  assert (WNI : win_addr_u addr i <> 0 -> ni + zlen inb <= win_addr_u addr i \/ win_addr_u addr i + 2 ^ is_wbits t <= ni).
  { intros HW0. destruct (WFACT HW0) as (pw & EIW & EPW & _ & _ & EAL). rewrite <- EPW, <- EAL. exact (WNI0 pw EIW). }
  assert (WLO : win_addr_u addr i <> 0 -> win_addr_u addr i mod 16 = 0 /\ win_addr_u addr i + 2 ^ is_wbits t <= lo).
  { intros HW0. destruct (WFACT HW0) as (pw & _ & _ & W16 & WL2 & _). split; [exact W16| exact WL2]. }
  assert (WZH : wr_at DUImg.psegs m S 48).
  { apply (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.SysStep.rw_cells_wr_at DUImg.psegs m S _ 48 ZH).
    rewrite zs_head_size. unfold ZSTREAM_PUB. clear. cbn. lia. }
  pose proof (GzIL.RodU.rod6_of_mem_inv_u m MI) as ICT.
  assert (LOSP' : lo + 1024 <= sp_) by (clear - LOSP; lia).
  (* the twin's run and the model's *)
  (* what PMF carries at malloc's NULL *)
  destruct HPM as (tt & jj & RW & R2 & F2 & fc2 & m2 & nout1 & SQ2 & SAt2 & UT2 & WT2 & DTR2 & HAW2 & -> & RF2 & FC2
                   & P10 & P2 & RK & TW2 & ENV2 & FR2 & KP2 & MI2 & RGm2 & NOUT1 & UNT1 & NPW & _).
  assert (RG0 : 0 <= sp_ - 464 /\ 0 <= S < 2 ^ 64 /\ 0 <= no < 2 ^ 64 /\ 0 <= addr (ii_s i) < 2 ^ 64).
  { destruct PP as (PP0 & _). split; [clear - LO0 LOSP'; lia|]. split; [clear - PP0 P47; lia|].
    split; [clear - NO0 NOB HW; lia|]. clear - LO0 LOSP' RSP A16' ALO; lia. }
  destruct RG0 as (RG1 & RG2 & RG3 & RG4).
  assert (INA : In (addr (ii_s i), addr (ii_s i) + 7176) (fp_of addr (O ++ iblocks i))).
  { pose proof (fp_ib_in _ _ _ (in_or_app O (iblocks i) _ (or_intror INS))) as X0. unfold SIZEOF_inflate_state in X0. exact X0. }
  (* updatewindow's resume to inflate's MEM return *)
  destruct (stageD F2 fc2 R2 RW ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              m2 S (addr (ii_s i)) ni no tt (ii_z i) inb w jj n TW2 RK RF2 P10 P2 SP47 ltac:(clear - HW; lia))
    as (R' & m3 & sx & cx & rx & RUN3 & EQL3 & A10 & FMOD3 & PUT3 & OLN3 & CONS & IR' & ZS' & HLD' & DT').
  destruct (GzIL.MemRun.msteps_mem DUImg.psegs _ _ RUN3 MI2) as (MI3 & WM3). cbn [ms_mem] in MI3, WM3.
  destruct FMOD3 as (FM3 & GR3).
  destruct NPW as (sxp & cxp & rxp & EQLp & PUTp).
  rewrite EQL3 in EQLp. injection EQLp as Ex Ecx Erx. subst sxp cxp rxp.
  assert (MUr3 : munch (Wr sp_ S (addr (ii_s i)) 0 (2 ^ is_wbits tt) no (zlen w)) m2 m3).
  { intros x Hx. apply FM3.
    pose proof (out_rs x sp_ S (addr (ii_s i)) 0 (2 ^ is_wbits tt) no 0 (zlen w) RG1 (proj2 RSP) RG2 RG3 RG4
                  ltac:(clear; lia) ltac:(clear - HW; lia) Hx) as Ox.
    cbn [OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Frame.outside] in Ox. destruct Ox as (_ & _ & _ & Ox). exact Ox. }
  assert (MU3' : munch ((lo, sp_) :: fp_of addr (O ++ iblocks i) ++ [(no, no + zlen w)]) m2 m3).
  { apply (munch_own m2 m3 (O ++ iblocks i) lo sp_ S (addr (ii_s i)) 0 (2 ^ is_wbits tt) no (zlen w) MUr3 LOSP).
    - exists ls, hs. split; [exact HsIn|]. split; [exact Ls1| exact Ls2].
    - exact INA.
    - intros HW0. exfalso. exact (HW0 eq_refl). }
  assert (CLX2 : X = [] \/ client c st2 sp no (zlen w)).
  { destruct CLX as [E|(CL & _)]; [left; exact E| right; exact (L_cframe c st st2 m m2 sp X no (zlen w) FR2 CL)]. }
  destruct (MgU.GzIL.PostG.own_or_client DUImg.psegs addr env frame client L_mi L_own L_cw L_trans L_mono c st2 m2 m3
              (O ++ iblocks i) sp tp lo X no (zlen w) ENV2 DST CLX2 MU3' WM3 MI3) as (ENV3 & FR3).
  assert (KXF3 : forall k1 k2 x, In (k1, k2) Kx -> k1 <= x < k2 ->
            (x < lo \/ sp_ <= x) /\ ~ (S <= x < S + 112) /\ ~ (no <= x < no + zlen w)
            /\ ~ (addr (ii_s i) <= x < addr (ii_s i) + 7176)
            /\ (0 <> 0 -> ~ (0 <= x < 0 + 2 ^ is_wbits tt))).
  { intros k1 k2 x Hk Hkx.
    pose proof DJK as DJK0. unfold disj_all in DJK0. rewrite Forall_forall in DJK0. pose proof (DJK0 _ Hk) as Dk.
    cbn [fst snd] in Dk.
    pose proof (disjoint_outside _ k1 (k2 - k1) x Dk ltac:(clear - Hkx; lia)) as Ok.
    unfold MgU.GzR.GzReadCallsG.istate_fp, ZSTREAM_PUB, ZSTREAM_SIZE in Ok. cbn [outside] in Ok.
    destruct Ok as (Ok1 & Ok2 & Ok3 & Ok4).
    pose proof KX as KX0. unfold kx_off in KX0. rewrite Forall_forall in KX0. pose proof (KX0 _ Hk) as Kk.
    split.
    { destruct Kk as [OWk|SPk].
      - destruct (owned_iv_facts addr env L_heap L_img L_al L_pos c st m (O ++ iblocks i) sp tp lo _ _ ENV OWk)
          as (lk & hk & _ & K1 & K2 & _ & _ & K5 & _). cbn [fst snd] in K1, K2.
        left. clear - K2 K5 Hkx. lia.
      - right. cbn [fst] in SPk. clear - SPk Hkx. lia. }
    split; [clear - Ok1 Ok3; lia|]. split; [exact Ok2|].
    split.
    { pose proof (MgU.GzIL.PostG.outside_In _ _ _ _ (fp_ib_in _ _ _ INS) Ok4) as N. unfold SIZEOF_inflate_state in N. exact N. }
    intros HW0. exfalso. exact (HW0 eq_refl). }
  pose proof (keeps_wr m2 m3 Kx lo sp_ S (addr (ii_s i)) 0 (2 ^ is_wbits tt) no (zlen w) MUr3 WM3 LOSP KXF3) as KP3.
  assert (RGm3 : GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m3)
    by exact (RG_trans _ m m2 m3 RGm2 (GzIL.InflPostR2U.RG_of _ m2 m3 GR3 WM3)).
  assert (UNT3 : forall x, no + ir_put rx <= x < no + zlen w -> m3 (wa x) = m (wa x)).
  { intros x Hx. rewrite <- (UNT1 x ltac:(rewrite <- PUTp; exact Hx)).
    apply FM3. apply out_As; [exact RG4|]. rewrite wa_unsigned by (clear - Hx PUT3 NO0 NOB; lia).
    clear - Hx ANO PUT3. lia. }
  (* the model's post *)
  destruct (inflate_den ivar_ref tt (mkZCall (map (fun v => v mod 256) inb) (zlen w)
              (InflateIeqApi.zs_with_dt (ii_z i) (dt_of jj))) Z_NO_FLUSH) as [t' zr2] eqn:EX2d.
  try rewrite EX2d in A10. try rewrite EX2d in OLN3. try rewrite EX2d in CONS. try rewrite EX2d in IR'.
  try rewrite EX2d in ZS'. try rewrite EX2d in HLD'. try rewrite EX2d in DT'.
  cbn [fst snd] in A10, OLN3, CONS, IR', ZS', HLD', DT'.
  destruct (inflate_den ivar_ref (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) as [s0d zr0d] eqn:EX0d.
  pose proof (IInflPostU.postD addr DD1 DD2 DD3 DD4 DD5 DD6 m m3 S ni no i inb w jj tt p1 p2 (ir_put rx) s0d zr0d t' zr2
                EW0 WB0 ltac:(rewrite ASK0; discriminate) EX0d EX2d SMx SQ2 SAt2 UT2 WT2 ZH WIN HW HN DTR2 RGm3 MI3 UNT3
                (eq_sym OLN3) IR' ZS' HLD') as PD.
  unfold ifin in PD. cbv beta iota zeta in PD.
  destruct PD as (ERC & RI & RR & CU & OL & ZH' & WOUT & BYT' & ZRI' & EIB & MSG').
  (* inflate returns *)
  apply implM_ret. eexists. split; [exact RUN3|].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact FC2|].
  split; [change (env c st2 m3 (O ++ iblocks (mkIState s0d (zr_strm zr0d) (ii_s i) None)) sp tp lo); rewrite EIB; exact ENV3|].
  split; [exact (L_trans c st st2 st2 m m2 m3 sp X FR2 FR3)|].
  split; [exact (GzP.GzCall.keeps_trans DUImg.psegs Kx m m2 m3 KP2 KP3)|].
  unfold RPOST, ifin. cbv beta iota zeta.
  split; [rewrite A10, ERC, gzw_wz; reflexivity|].
  split; [exact RI|]. split; [exact RR|]. split; [exact CU|]. split; [exact OL|]. split; [exact ZH'|].
  split; [exact WOUT|]. split; [exact BYT'|]. split; [exact ZRI'|].
  split; [| exact MSG'].
  exists []. rewrite app_nil_r. split; [exact EIB|]. cbn. split; [exact I|]. split; constructor.
Qed.

(** ** the whole call *)
Lemma win_noask : forall (m : mem) S (i : istate ptr) pw zc,
  zriUI addr m S i -> ii_w i = Some pw -> snd (inflate_p ivar_ref None (ii_x i) zc Z_NO_FLUSH) = None.
Proof.
  intros m S i pw zc ((SM & t & SQ & SAt) & WN & _) EW.
  apply InflateWinBlkR.inflate_p_noask.
  pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct IV as (_ & _ & _ & _ & _ & _ & WB & _).
  assert (EW' : win_addr_u addr i <> 0) by (unfold win_addr_u; rewrite EW; exact (WN pw EW)).
  pose proof SQ as (CE & _). unfold InflateIeq.icoreq in CE.
  assert (EB : is_window_blk t = is_window_blk (ii_x i)) by (injection CE; intros; assumption).
  rewrite <- EB. intros E. apply EW'. apply (proj2 WB). exact E.
Qed.

Lemma inflate_call_U : forall (O : list (ptr * Z)) (X Kx : list (Z * Z)) (S ni no : Z) (i : istate ptr) (inb w : list Z)
    (p1 p2 : list byte),
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 ->
  (ni + zlen inb <= no \/ no + zlen w <= ni) ->
  (X <> [] -> no + zlen w <= 0x10000 \/ 0x62000 <= no) ->
  MgU.GzR.GzReadCallsG.dst_ok addr (O ++ iblocks i) X no (zlen w) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: MgU.GzR.GzReadCallsG.istate_fp addr iblocks S i) Kx ->
  owned_in addr (O ++ iblocks i) ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) no (zlen w) ->
  call_contract DUImg.psegs env frame MgU.GzR.GzReadCallsG.GZC_INFLATE inflate_stack (O ++ iblocks i)
    (gi_inflate_of (gmalloc gops) (gfresh gops) i inb (zlen w)) X Kx
    (fun r => O ++ iblocks (fst (fst (fst (fst r)))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2)
       /\ zriUI addr m S i /\ bytes_at DUImg.psegs m ni (gz_bytes inb) /\ u8arr DUImg.psegs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw Z_NO_FLUSH
       /\ owned_in addr (O ++ iblocks i) [(ni, ni + zlen inb)]
       /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) ni (zlen inb)
       /\ kx_off addr (O ++ iblocks i) sp Kx /\ (X = [] \/ (client c s sp no (zlen w) /\ 0 < no /\ no + zlen w < 2 ^ 63)))
    (RPOST O S ni no i inb w).
Proof.
  intros O X Kx S ni no i inb w p1 p2 HW HN NIO XIMG DST DJK OWS DJO.
  unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c st lo
         ENV PRE LOSP0 SP16 FC0.
  assert (LOSP : lo <= bv_unsigned sp - 1024) by (clear - LOSP0 STK_F; lia).
  assert (LOSPM : lo + 320 + cstack_of CMalloc <= bv_unsigned sp) by (clear - LOSP0 STK_M; lia).
  destruct PRE as (ZH & ZRI & SRC & WIN & -> & -> & OWI & DJI & KX & CLX).
  assert (IZ : izc_ok inb (zlen w) = true).
  { unfold izc_ok. unfold zlen in HW, HN |- *.
    apply andb_true_intro; split; [apply andb_true_intro; split|];
      first [apply Z.ltb_lt | apply Z.leb_le]; clear - HW HN; lia. }
  unfold gi_inflate_of. rewrite IZ. cbn [negb].
  destruct (ii_w i) as [pw|] eqn:EW.
  - (* a window already: no ask *)
    destruct (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) as [[s0m zr0] ask] eqn:EX0.
    assert (EA : ask = None).
    { pose proof (win_noask m S i pw (izc i inb (zlen w)) ZRI EW) as N. rewrite EX0 in N. exact N. }
    subst ask.
    pose proof (case_R_call O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m c st lo s0m zr0 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX
                  LOSP SP16 FC0 EX0) as H.
    rewrite EW in H. exact H.
  - destruct (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) as [[s0m zr0] [n|]] eqn:EX0.
    + (* the window's malloc *)
      cbn [fst snd].
      apply (case_W_call O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m c st lo n _ _ _ HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX
               LOSP SP16 FC0 EW LOSPM ltac:(rewrite EX0; reflexivity)).
      intros r st2 ms2 HPM. cbv beta. destruct r as [pg|].
      * exact (case_G_rest O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m c st lo n pg st2 ms2 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI
                 KX CLX LOSP SP16 FC0 EW ltac:(rewrite EX0; reflexivity) HPM).
      * exact (case_D_rest O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m c st lo n st2 ms2 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI
                 KX CLX LOSP SP16 FC0 EW ltac:(rewrite EX0; reflexivity) HPM).
    + (* no ask *)
      cbn [fst snd].
      pose proof (case_R_call O X Kx S ni no i inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                    s10 s11 t3 t4 t5 t6 F fc m c st lo s0m zr0 HW HN NIO XIMG DST DJK OWS DJO ENV ZH ZRI SRC WIN OWI DJI KX CLX
                    LOSP SP16 FC0 EX0) as H.
      rewrite EW in H. exact H.
Qed.

(** P5: inflate's call contract at gzio's plain instance *)
Theorem inflate_spec_U :
  (forall i inb ao, gi_inflate gops i inb ao = gi_inflate_of (gmalloc gops) (gfresh gops) i inb ao) ->
  MgU.GzR.GzReadCallsG.inflate_specN DUImg.psegs gops inflate_stack addr (zriUI addr) i_tin i_tout iblocks env frame client.
Proof.
  intros GI. unfold MgU.GzR.GzReadCallsG.inflate_specN.
  intros O X Kx S ni no i inb w p1 p2 HW HN NIO XIMG DST DJK OWS DJO.
  rewrite GI. exact (inflate_call_U O X Kx S ni no i inb w p1 p2 HW HN NIO XIMG DST DJK OWS DJO).
Qed.

(** pc-inflate U5: the same contract stated at        's MU image name (DUImg.psegs and MgU.Lib.ImageU.usegs are both
    Tgt_minigzip_fuzzer_ubsan.M.loaded_segments, by definition) *)
Lemma psegs_usegs : DUImg.psegs = MgU.Lib.ImageU.usegs.
Proof. reflexivity. Qed.

Theorem inflate_spec_U_usegs :
  (forall i inb ao, gi_inflate gops i inb ao = gi_inflate_of (gmalloc gops) (gfresh gops) i inb ao) ->
  MgU.GzR.GzReadCallsG.inflate_specN MgU.Lib.ImageU.usegs gops inflate_stack addr (zriUI addr) i_tin i_tout iblocks env frame client.
Proof. rewrite <- psegs_usegs. exact inflate_spec_U. Qed.

End R.
