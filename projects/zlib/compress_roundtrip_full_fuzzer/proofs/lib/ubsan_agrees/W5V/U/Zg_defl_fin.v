(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_defl_fin.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_putmsb OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_defl_fin: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac post_call_keep segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  pose proof MUc as MUKEEP;
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).

Lemma swrap_loc : forall z, bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. intro z. reflexivity. Qed.

Section FING.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_fing : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  DKS L flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using HTFB CTX inp.

  intros Q X HFL RW W2 TRL KOK KEND KT1 KT0. unfold DKS. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  unfold deflR.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KT1 F4). specialize (KT0 F4). specialize (TRL F4). clear KOK.
    pose proof DI as DI0. destruct DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
    destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_zs ZS. open_A GA.
    lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    zs.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zs; zs; eapply (KEND ltac:(lia)); exact DI0.
    assert (WP : 0 < ds_wrap X) by lia. specialize (KT1 WP). specialize (KT0 WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS & RAO & FPOK & EWR & RPF & ROOMF).
    clear KEND TRL.
    zs. zs. zstep. closed_br.
    clear GA ZS.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    pose proof (wmono_refl usegs m') as WR0.
    zs. zs. zs. zs.
    destruct DI0 as (DR0 & DO0 & RO0 & FR0 & ST0 & _ & _ & MI0). unfold defl_frame in FR0.
    set (ADL := cs_adler (ds_strm X)).
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf.
    assert (SFX : sub_fp [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r)).
    { unfold sub_fp, defl_W. intros x Hx. cbn [outside] in *. destruct_ands Hx. repeat split; try exact I; intro; slia. }
    set (MUold := munch (defl_W L rest0 lo r) me m') in MU.
    call (putShortMSB_spec L X (wrap32 (Z.shiftr ADL 16)) (bv_swrap 32 (Z.shiftr ADL 16 + 0)) lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: try first [ exact DR0
               | exact MI0
               | (rewrite ESP; unfold dlay_below; lia)
               | (rewrite ESP; lia)
               | exact RP0
               | lia
               | (unfold wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; unfold bv_swrap, bv_wrap, bv_modulus; Z.div_mod_to_equations; lia)
               | (unfold bv_swrap, bv_wrap, bv_modulus, wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia)
               | reflexivity
               | (unfold sx32, wz; reflexivity) ].
    Unshelve.
    all: try first [ eassumption | exact DR0 | exact MI0 | exact RP0 | (rewrite ESP; unfold dlay_below; lia) | (rewrite ESP; lia) | lia | (unfold wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; unfold bv_swrap, bv_wrap, bv_modulus; Z.div_mod_to_equations; lia) | (unfold bv_swrap, bv_wrap, bv_modulus, wrap32; change 4294967295 with (2^32-1); rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia) | (rewrite wrap32_mod; apply Z.mod_pos_bound; lia) | (rewrite swrap_loc, wrap32_mod; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia) | reflexivity ].
    name_mem mA.
    assert (MUn : munch (defl_W L rest0 lo r) me mA) by (eapply munch_trans; [ exact MU | eapply (munch_weaken [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r) m' mA SFX); exact MUf ]).
    pose proof POST as POST2. destruct POST2 as [ZSA STA]. unfold dzs in ZSA. destruct ZSA as (pA1 & pA2 & pA3 & rA & ZH). unfold zs_call_cells, zs_priv_cells in ZH. cbn [app] in ZH.
    destruct STA as [GAa GBa GCa GDa Glta Gdta Gbta Gblca Gheapa Gdepa Gwina Gprevа Gheada Gpenda LENSa LAYa]. open_A GAa.
    rd_lo2 ZH 96%nat.
    zs.
    set (MUoldB := munch (defl_W L rest0 lo r) me mA) in MUn.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] mA) as MUg.
    assert (LAND16 : Z.land ADL 65535 = ADL mod 2^16) by (change 65535 with (Z.ones 16); apply Z.land_ones; lia).
    assert (RADA : 0 <= ADL < 2^64) by exact RAD.
    assert (HADL : cs_adler (ds_strm (putShortMSB X (wrap32 (Z.shiftr ADL 16)))) = ADL) by (unfold putShortMSB, put_byte; cbn; reflexivity).
    zs. zs.
    call (putShortMSB_spec L (putShortMSB X (wrap32 (Z.shiftr ADL 16))) (Z.land ADL 65535) (Z.land ADL 65535) lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: try first [ exact POST
               | exact MI1
               | (rewrite ESP; unfold dlay_below; lia)
               | (rewrite ESP; lia)
               | (unfold putShortMSB, put_byte in *; dsred; lia)
               | lia
               | (change 65535 with (2^16-1); rewrite Z.land_ones by lia; lia)
               | (unfold zx16; change 65535 with (2^16-1); rewrite Z.land_ones by lia; rewrite Z_to_bv_unsigned; reflexivity)
               | (unfold zx16; change 65535 with (2^16-1); rewrite Z_to_bv_unsigned; reflexivity)
               | (rewrite HADL; unfold zx16; rewrite unsigned_lit by lia; f_equal; change 65535 with (2^16-1); rewrite Z.land_ones by lia; reflexivity)
               | reflexivity ].
    Unshelve.
    all: try first [ exact POST
               | exact MI1
               | (rewrite ESP; unfold dlay_below; lia)
               | (rewrite ESP; lia)
               | (unfold putShortMSB, put_byte in *; dsred; lia)
               | lia
               | (change 65535 with (2^16-1); rewrite Z.land_ones by lia; lia)
               | (unfold zx16; change 65535 with (2^16-1); rewrite Z.land_ones by lia; rewrite Z_to_bv_unsigned; reflexivity)
               | (unfold zx16; change 65535 with (2^16-1); rewrite Z_to_bv_unsigned; reflexivity)
               | (rewrite HADL; unfold zx16; rewrite unsigned_lit by lia; f_equal; change 65535 with (2^16-1); rewrite Z.land_ones by lia; reflexivity)
               | reflexivity ].
    rewrite HADL. unfold zx16. rewrite unsigned_lit by lia. f_equal. symmetry. exact LAND16.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mB end.
    match goal with H : munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] mA mB |- _ => pose proof H as CM2 end.
    assert (MUnB : munch (defl_W L rest0 lo r) me mB) by (eapply munch_trans; [exact MUn | eapply (munch_weaken [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] (defl_W L rest0 lo r) mA mB SFX); exact CM2]).
    pose proof MUf as MUchain.
    assert (DOUTB : dout mB L rest0 (ds_strm X)) by (eapply (dout_munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m' mB L rest0 (ds_strm X) DO0 RO0 MUchain WR0); cbn [disjoint_from]; slia).
    clear MUn CM2 MUchain.
    set (MUoldC := munch (defl_W L rest0 lo r) me mB) in MUnB.
    clear MUf MUg.
    zs. zs.
    pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB.
    zh_drop_defs; eapply evt_cut; [ eapply (flush_pending_spec HTFB L (put_adler X) rest0 (zlength inp) lo) | post_call_keep usegs mB ].
    all: try first [ eassumption
               | exact MI1
               | (rewrite ESP; exact STK)
               | (rewrite ESP; lia)
               | (rewrite ESP; unfold dlay_below; lia)
               | exact IO
               | exact FPOK
               | (unfold put_adler, putShortMSB, put_byte; dsred; rewrite LBS; reflexivity)
               | (unfold put_adler, putShortMSB, put_byte; dsred; exact RAO)
               | exact (unbox _ ROOMF)
               | reflexivity ].
    rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))).
    name_mem mD.
    assert (MUE : munch (defl_W L rest0 lo r) me mD) by (eapply munch_trans; [exact MUnB | refine (munch_weaken _ _ _ _ _ MUKEEP); unfold sub_fp, defl_W; intros xq Hxq; cbn [outside] in *; destruct_ands Hxq; rewrite ?ESP in *; repeat split; try exact I; intro; slia]).
    clear MUKEEP. unfold defl_W in MUE.
    lazymatch goal with H : stk usegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    revert DRF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_adler X)). intros s2 DRF DOF EWR RPF ROOMF KT1 KT0.
    destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl usegs mD) as WMf.
    assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
    zs. rewrite EWR, EW. zstep. closed_br. zs. zs. name_mem mE. zs.
    tr_groups MUf WMf.
    assert (DIE : DINV L rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
    { split; [split|].
      - exact ZSF.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend | close_lens LENSF | exact LAYF].
      - split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOMF|]. split; [exact FR0|]. split; [exact (stk_merge usegs mE lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))|]. split; [exact MUE|]. split; [eassumption| eassumption]. }
    destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
    + rewrite P0. zs. zs. eapply (KT1 P0). exact DIE.
    + zs. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
      zs. eapply (KT0 PN). exact DIE.
  - zs. zs. eapply (KOK ltac:(lia)). exact DI.
Qed.
End FING.
