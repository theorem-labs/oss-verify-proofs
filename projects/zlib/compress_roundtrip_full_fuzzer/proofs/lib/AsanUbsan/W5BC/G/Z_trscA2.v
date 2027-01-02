(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Z_trscA2.v md5                                  *)
(* w5b-carry P4 (          ): W5B/BOBB/Z_trscA2.v from live:BOBb/Z_trscA2.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ScanModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trscA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Notation Wsb lo sp T NT L := [(lo%Z, bv_unsigned sp); (T%Z, (T + 4 * NT)%Z); (dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition scan_tree_postA {ALLOC : allocator} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5
  word) (fc : fcsr0)
    (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (t : tree_id) (mc lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 2904)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ stk bosegs m' lo (bv_unsigned sp)
    /\ DSTAGs haG bosegs m' L (scan_tree s t mc) wsG hsG lbG.

Lemma scan_tree_unfold : forall s t mc f, Z.to_nat (mc + 1) = S f -> (t = TL \/ t = TD) ->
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

Section SCS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma scan_tree_specA : forall {wsG hsG lbG : Z} (Σ : rts RT) (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haG bosegs m L s wsG hsG lbG -> mem_inv bosegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk bosegs m lo (bv_unsigned sp) -> lo + ZB_SC_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  (t = TL \/ t = TD) -> 0 <= mc -> mc + 1 < tsize t ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl s t) i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get (tree_dl s t) i <= 15) ->
  a0 = wz (dl_As L) -> a1 = wz (dl_As L + toff t) -> a2 = wz mc ->
  evt bosegs (scan_tree_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s t mc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZB_SCAN_TREE) fc None m (seg_rom bosegs)).
Proof using AF.
  intros until m. intros ST MI CC HA LOW LV STK LO TOP Ht Rmc RmcN HDL HLEN Ea0 Ea1 Ea2. unfold ZB_SC_STACK in LO.
  open_DSTAGs ST. lay_openAG LAY.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  destruct (Z.to_nat (mc + 1)) as [|f] eqn:Ef; [lia|].
  destruct Ht as [-> | ->]; cbn [toff tsize tree_dl tree_fc] in *.
  -
    assert (AM : forall m', munch (Wsb lo sp (dl_As L + 212) 573 L) m m' -> wmono bosegs m m' -> ART RT Σ m').
    { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA ltac:(unfold STACK_WIN; lia) MU' WM').
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia| apply wclient_nil]. }
    unfold dlt, u16arr in Glt. unfold dbt, u16arr in Gbt.
    eapply evt_mono.
    { eapply (scan_tree_bodyA RT AF Σ L LAY INs (dl_As L + 212) 573 mc (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_bl_tree_dl s) (set_Len s TL (mc + 1) 65535) TL (ds_bl_tree_fc s) lo
                ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
      1:{ exact Glt. } 1:{ exact (lnag_ltd _ LENS). } 1:{ exact Gbt. } 1:{ exact (lnag_btf _ LENS). } 1:{ exact MI. } 1:{ exact CC. }
      1:{ exact STK. } 1:{ unfold ZB_SC_STACK; lia. } 1:{ unfold USTACK_TOP; lia. } 1:{ unfold STACK_WIN; lia. } 1:{ exact AM. }
      1:{ Z.div_mod_to_equations. lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RmcN. }
      1:{ intros i. reflexivity. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Ea0. } 1:{ exact Ea1. } 1:{ exact Ea2. } }
    intros ms' P. unfold scan_tree_body_post in P.
    destruct P as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & b' & m' & -> & MU & WM & MI' & STK' & ART & ARB & LNB' & ER).
    tr_groupsAGs MU.
    unfold scan_tree_postA. exn_16. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|].
    rewrite (scan_tree_unfold s TL mc f Ef ltac:(left; reflexivity)). change (Len s TL 0) with (arr_get (ds_dyn_ltree_dl s) 0). rewrite Ef in ER. rewrite ER.
    constructor; [exact GA| exact GB| exact GC| exact GD| unfold dlt, u16arr; exact ART| exact Gdt| unfold dbt, u16arr; exact ARB| exact Gblc
      | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY| assumption| assumption].
    destruct LENS; constructor; cbn -[arr_len Z.add]; rewrite ?arr_len_set; first [assumption| lia].
  -
    assert (AM : forall m', munch (Wsb lo sp (dl_As L + 2504) 61 L) m m' -> wmono bosegs m m' -> ART RT Σ m').
    { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA ltac:(unfold STACK_WIN; lia) MU' WM').
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia| apply wclient_nil]. }
    unfold ddt, u16arr in Gdt. unfold dbt, u16arr in Gbt.
    eapply evt_mono.
    { eapply (scan_tree_bodyA RT AF Σ L LAY INs (dl_As L + 2504) 61 mc (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) (ds_bl_tree_dl s) (set_Len s TD (mc + 1) 65535) TD (ds_bl_tree_fc s) lo
                ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
      1:{ exact Gdt. } 1:{ exact (lnag_dtd _ LENS). } 1:{ exact Gbt. } 1:{ exact (lnag_btf _ LENS). } 1:{ exact MI. } 1:{ exact CC. }
      1:{ exact STK. } 1:{ unfold ZB_SC_STACK; lia. } 1:{ unfold USTACK_TOP; lia. } 1:{ unfold STACK_WIN; lia. } 1:{ exact AM. }
      1:{ Z.div_mod_to_equations. lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RmcN. }
      1:{ intros i. reflexivity. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Ea0. } 1:{ exact Ea1. } 1:{ exact Ea2. } }
    intros ms' P. unfold scan_tree_body_post in P.
    destruct P as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & b' & m' & -> & MU & WM & MI' & STK' & ART & ARB & LNB' & ER).
    tr_groupsAGs MU.
    unfold scan_tree_postA. exn_16. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|].
    rewrite (scan_tree_unfold s TD mc f Ef ltac:(right; reflexivity)). change (Len s TD 0) with (arr_get (ds_dyn_dtree_dl s) 0). rewrite Ef in ER. rewrite ER.
    constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| unfold ddt, u16arr; exact ART| unfold dbt, u16arr; exact ARB| exact Gblc
      | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY| assumption| assumption].
    destruct LENS; constructor; cbn -[arr_len Z.add]; rewrite ?arr_len_set; first [assumption| lia].
Qed.
End SCS.
