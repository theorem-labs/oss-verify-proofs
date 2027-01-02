(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_scan2G — U G copy of                    at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_scan2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                     md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Z_tr_scan2G.v, source md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_fbpure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_scan1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.ScanModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition scan_tree_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (s : deflate_state) (t : tree_id) (mc lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 2904)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DSTG m' L (scan_tree s t mc) /\ dszG (scan_tree s t mc) WS HS LB. (*        gfix4: today's post (r8 scan2G l.42) *)

Lemma scan_tree_unfoldG : forall s t mc f, Z.to_nat (mc + 1) = S f -> (t = TL \/ t = TD) ->
  scan_tree s t mc = scan_tree_loop (S f) (set_bl_tree_fc (set_Len s t (mc + 1) 65535) (ds_bl_tree_fc s)) t mc 0 (-1) (Len s t 0) 0
                       (if Len s t 0 =? 0 then 138 else 7) (if Len s t 0 =? 0 then 3 else 4).
Proof.
  intros s t mc f Ef Ht. unfold scan_tree. rewrite Ef.
  destruct Ht as [-> | ->];
    (change (ds_bl_tree_fc s) with (ds_bl_tree_fc (set_Len s _ (mc + 1) 65535)) at 1 || idtac);
    [ change (ds_bl_tree_fc s) with (ds_bl_tree_fc (set_Len s TL (mc + 1) 65535))
    | change (ds_bl_tree_fc s) with (ds_bl_tree_fc (set_Len s TD (mc + 1) 65535)) ];
    rewrite sbf_self; destruct (_ =? 0); reflexivity.
Qed.

Lemma scan_tree_specG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (t : tree_id) (mc lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L s -> dszG s WS HS LB -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SC_STACK -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  (t = TL \/ t = TD) -> 0 <= mc -> mc + 1 < tsize t ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl s t) i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get (tree_dl s t) i <= 15) ->
  a0 = wz (dl_As L) -> a1 = wz (dl_As L + toff t) -> a2 = wz mc ->
  evt usegs (scan_tree_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s t mc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_SCAN_TREE) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST SZ MI STK LO BEL Ht Rmc RmcN HDL HLEN Ea0 Ea1 Ea2.
  pose proof SZ as (SZw & SZh & SZl).
  pose proof (dlayR_of _ _ _ _ _ _ ST SZ) as LAYR. pose proof (proj2 LAYR) as GRNG0. (*        gfix4: scan_tree_bodyG takes dlayR *)
  open_DSTG ST. pose proof LAY as LAY0. lay_openG LAY0. pose proof BEL as BEL0. below_openG BEL0. pose proof (lgo_s _ _ _ _ LAY) as BK. unfold blk_ok in BK.
  destruct (Z.to_nat (mc + 1)) as [|f] eqn:Ef; [lia|].
  destruct Ht as [-> | ->]; cbn [toff tsize tree_dl tree_fc] in *.
  - (* [comment removed for export] *)
    unfold dlt, u16arr in Glt. unfold dbt, u16arr in Gbt.
    eapply evt_mono.
    { eapply (scan_tree_bodyG L WS HS LB (dl_As L + 212) 573 mc (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_bl_tree_dl s) (set_Len s TL (mc + 1) 65535) TL (ds_bl_tree_fc s) lo
                ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
      1:{ exact Glt. } 1:{ exact (lng_ltd _ LENS). } 1:{ exact Gbt. } 1:{ exact (lng_btf _ LENS). } 1:{ exact MI. } 1:{ exact LAYR. }
      1:{ exact STK. } 1:{ exact LO. } 1:{ exact BEL. } 1:{ Z.div_mod_to_equations. lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RmcN. }
      1:{ intros i. reflexivity. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Ea0. } 1:{ exact Ea1. } 1:{ exact Ea2. } }
    intros ms' P. unfold scan_tree_body_postG in P.
    destruct P as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & b' & m' & -> & MU & WM & MI' & STK' & ART & ARB & LNB' & ER).
    tr_groupsG MU WM.
    unfold scan_tree_postG. do 16 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|].
    rewrite (scan_tree_unfoldG s TL mc f Ef ltac:(left; reflexivity)). change (Len s TL 0) with (arr_get (ds_dyn_ltree_dl s) 0). rewrite Ef in ER. rewrite ER.
    split; [| first [exact SZ | (clear -SZ; destruct s; exact SZ)]]. (*        gfix4: the post's dszG conjunct *)
    constructor; [exact GA| exact GB| exact GC| exact GD| unfold dlt, u16arr; exact ART| exact Gdt| unfold dbt, u16arr; exact ARB| exact Gblc
      | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY| first [exact GEO | (clear -GEO; destruct s; exact GEO)]].
    destruct LENS; constructor; cbn -[arr_len Z.add]; rewrite ?arr_len_set; first [assumption| lia].
  - (* [comment removed for export] *)
    unfold ddt, u16arr in Gdt. unfold dbt, u16arr in Gbt.
    eapply evt_mono.
    { eapply (scan_tree_bodyG L WS HS LB (dl_As L + 2504) 61 mc (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) (ds_bl_tree_dl s) (set_Len s TD (mc + 1) 65535) TD (ds_bl_tree_fc s) lo
                ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
      1:{ exact Gdt. } 1:{ exact (lng_dtd _ LENS). } 1:{ exact Gbt. } 1:{ exact (lng_btf _ LENS). } 1:{ exact MI. } 1:{ exact LAYR. }
      1:{ exact STK. } 1:{ exact LO. } 1:{ exact BEL. } 1:{ Z.div_mod_to_equations. lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RmcN. }
      1:{ intros i. reflexivity. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Ea0. } 1:{ exact Ea1. } 1:{ exact Ea2. } }
    intros ms' P. unfold scan_tree_body_postG in P.
    destruct P as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & b' & m' & -> & MU & WM & MI' & STK' & ART & ARB & LNB' & ER).
    tr_groupsG MU WM.
    unfold scan_tree_postG. do 16 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|].
    rewrite (scan_tree_unfoldG s TD mc f Ef ltac:(right; reflexivity)). change (Len s TD 0) with (arr_get (ds_dyn_dtree_dl s) 0). rewrite Ef in ER. rewrite ER.
    split; [| first [exact SZ | (clear -SZ; destruct s; exact SZ)]]. (*        gfix4: the post's dszG conjunct *)
    constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| unfold ddt, u16arr; exact ART| unfold dbt, u16arr; exact ARB| exact Gblc
      | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY| first [exact GEO | (clear -GEO; destruct s; exact GEO)]].
    destruct LENS; constructor; cbn -[arr_len Z.add]; rewrite ?arr_len_set; first [assumption| lia].
Qed.
