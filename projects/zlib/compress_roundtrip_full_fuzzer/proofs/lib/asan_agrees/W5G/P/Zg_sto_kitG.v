(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_kitG.v md5                                 ; module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_kitG — deflate_stored's walk kit at every deflateInit2 geometry (mmap-port,           ; geometry
      pin, kit for the stored family; beside Zg_sto_kit, whose names keep the old sizes)

    [sto_frameG] is Zg_sto_kit's frame with its spilled min_block slot (48(sp)) at [mbG WS LB]: the prologue
    (        ..        ) stores [MIN (pending_buf_size - 5) w_size], which is [w_size] only when
    [4 * LB - 5 >= WS] (old: 32768 both ways).  [mbG WS LB] is that min_block (pending_buf_size = 4 * LB, RefDeflSafeS
    [se_pbs]).  [sto_ctxG] / [STOINVG] / [TKG] / [TK10G] / [TK11G] are the context, invariant and continuation shapes
    over the G layout and [DREPG] + [dszG]; [sto_dinG] / [sto_epiG] are Zg_sto_kit's two lemmas.  The constants,
    [stoR], [sto_c24] carry no geometry and are Zg_sto_kit's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_kit.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_kit.v md5                                  (base W5R/P/Zg_sto_kit.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_kit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 3b930449158fe79ceb6a3daaa7d9b9f9 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.InitMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5G.P.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5G.P.Zg_sto_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** deflate_stored's first min_block at the geometry: [wrap32 (MIN (pending_buf_size - 5) w_size)]. *)
Definition mbG (WS LB : Z) : Z := wrap32 (MIN (LB * 4 - 5) WS).

Lemma mbG_old : mbG 32768 16384 = 32768. Proof. reflexivity. Qed.

(** At every geometry ([geoG_ranges]: 512 <= WS <= 32768, 128 <= LB <= 32768) min_block is in [507, WS]. *)
Lemma mbG_range : forall WS LB, 512 <= WS <= 32768 -> 128 <= LB <= 32768 -> 507 <= mbG WS LB <= WS.
Proof.
  intros WS LB HW HL. unfold mbG, MIN. destruct (Z.ltb_spec WS (LB * 4 - 5));
    rewrite wrap32_mod, Z.mod_small by lia; lia.
Qed.

Lemma sto_c48 : forall flush, 0 <= flush <= 5 ->
  Z.b2z ((flush + -4) mod 18446744073709551616 <? 1) = (if flush =? 4 then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.


Ltac sr :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty))
         (Some ?x3) (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty)))
       (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5)
                         (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty))))
     None
     (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4)
                   (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty)))
       (Some ?x2) (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6)
                         (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))) _ ?pc _ _ _ _) =>
      idtac "== pc" pc; idtac "s1" x9; idtac "a0" x10; idtac "a1" x11; idtac "a2" x12; idtac "a3" x13; idtac "a4" x14;
      idtac "a5" x15; idtac "a6" x16; idtac "s2" x18; idtac "s3" x19; idtac "s4" x20; idtac "s5" x21; idtac "s6" x22; idtac "s7" x23;
      idtac "s10" x26; idtac "s11" x27
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "== pc (non-mkR regs)" pc
  end.

(** The geometry a rep and its size equations give: [Rgw] / [Rgh] / [Rgl] over the state's sizes, [SZw] / [SZh] / [SZl]
    tying them to [WS] / [HS] / [LB], and min_block's range. *)
Ltac sto_geo DR SZ :=
  let GE := fresh "GEOs" in pose proof (stg_geo _ _ _ _ (proj2 DR)) as GE;
  let a := fresh "SZw" in let b := fresh "SZh" in let c := fresh "SZl" in pose proof SZ as (a & b & c);
  let x := fresh "Rgw" in let y := fresh "Rgh" in let z := fresh "Rgl" in pose proof (geoG_ranges _ GE) as (x & y & z);
  lazymatch type of SZ with dszG _ ?W _ ?B =>
    let M := fresh "MB" in pose proof (mbG_range W B ltac:(lia) ltac:(lia)) as M end.

(* 1.4 (as the imported sto_frame): sp+0 is never written (j0: the carve's 8 junk bytes); ai0 at 8, lz at 16,
   flush at 24, (flush<>0) at 32, min_block at 40 (here the geometry's mbG), (flush==4) at 48. *)
Definition sto_frameG (j0 : list byte) (flush ai0 lz WS LB : Z) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz ai0); C8 (wz lz); C8 (wz flush); C8 (wz (if flush =? 0 then 0 else 1)); C8 (wz (mbG WS LB));
   C8 (wz (if flush =? 4 then 1 else 0));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Lemma sto_frameG_old : forall j0 flush ai0 lz r, sto_frameG j0 flush ai0 lz 32768 16384 r = sto_frame j0 flush ai0 lz r.
Proof. reflexivity. Qed.

Record sto_ctxG (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop :=
  mkStoCtxG {
  tcg_lo : lo <= bv_unsigned (r_sp r) - Z_STORED_STACK;
  tcg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tcg_lay : dlay_okG L WS HS LB;
  tcg_bel : dlay_belowG L WS HS LB lo (bv_unsigned (r_sp r));
  tcg_io : dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo;
  tcg_din : din me L inp }.

Lemma sto_ctx_G : forall L inp rest0 lo r me, sto_ctx L inp rest0 lo r me -> sto_ctxG L 32768 32768 16384 inp rest0 lo r me.
Proof.
  intros L inp rest0 lo r me [LO SP LAY BEL IO DIN]. constructor; try assumption;
    first [apply dlay_ok_G | apply dlay_below_G | apply dio_sep_G]; assumption.
Qed.

Definition STOINVG (L : dlay) (WS HS LB flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -160) (sto_frameG j0 flush ai0 lz WS LB r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -160)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition TKG (L : dlay) (WS HS LB flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition TK10G (L : dlay) (WS HS LB flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (v : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 (wz v) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

(* at Z_STO_LASTT: a0 = a1 = strstart, a3 = flush *)
Definition TK11G (L : dlay) (WS HS LB flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y12 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 (wz (ds_strstart X)) (wz (ds_strstart X)) y12 (wz flush) y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Section KITG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.

Lemma sto_dinG : forall m, munch (slow_WG L WS HS LB rest0 lo r) me m -> din m L inp.
Proof using CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_STORED_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold slow_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5. pose proof (iog_io _ _ _ _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma sto_epiG : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) Z_STO_EPI code dF.
Proof using CTX.
  intros lz dF code. unfold TK10G. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  unfold sto_frameG in FR. unfold Z_STO_EPI, stoR, stoR7.
  pose proof (sto_dinG m' MU) as DIN. unfold slow_WG in MU.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 13 zs.
  release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
(* 1.4: li a1,8; sw a1,16(s7) (s->bi_used = 8, a junk cell); j epi. The G twin of the imported sto_epi_bu
   (Z_STO_EPIBU comes by import too). *)
Lemma sto_epi_buG : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) Z_STO_EPIBU code dF.
Proof using CTX.
  intros lz dF code. pose proof (sto_epiG lz dF code) as E. unfold TK10G in E |- *. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_EPIBU, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  open_DSTG ST. open_D GD. unfold slow_WG in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl psegs m') as WMf.
  zs. zs. zs. name_mem mB.
  unfold stoR, stoR7 in E. eapply E.
  tr_groupsG MUf WMf.
  split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
  { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY| exact GEO]. }
  split; [exact SZ|].
  split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
  split; [exact RM|]. split; [eexists; unfold sto_frameG; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End KITG.
