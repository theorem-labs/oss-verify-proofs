(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5V (                  , the UBSan bridge): copy of                    md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V (                    the 1.4 draft's W5V twin made the same way, by                        over                                     ). *)
(*                     the UBSan 1.4 port (DEV draft;           s2,            split-u-r2         ):        's UBSan
   1.3.1 text (below) merged with plain's 1.3.1 -> 1.4 delta (                             over           's relocated
   stage copy, then                       ), each 1.4 step read by hand from the UBSan 1.4 deflateReset (       ,
   81 instructions; trap         =      , at 1.3.1         (every trap literal of this text moved by                       ); memset         =       ; configuration_table
           =       ;            v14scope/img-ubsan14.dis). The replay table line of the stage copy is dropped: no
   proof in this text replays. *)
(* zlib 1.4: plain side =             's W5R at 1.4 (                W5R/P/Zg_dresetG.v). *)
(* w5u-carry (       ): U/Zg_dresetG.v, source md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Ltac ckf := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv_concl_iota | first [ (symmetry; solve_cond) | (match goal with H1 : Z.land ?x 7 = 0 |- context[Z.land ?x 7] => rewrite H1 end; reflexivity) ] ] end.
Ltac zsk := first [zs | (ckf; zs)].

Ltac ustepz T :=
  let t := eval cbv in T in
  zs;
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ (if _ then Z_to_bv 64 t else _) _ _ _ _) => gdecide_false
       | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 t) _ _ _ _) => br_true
       end).
Ltac uwalkz X T :=
  let x := eval cbv in X in
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail
          | _ => ustepz T
          end).

Lemma rw_cells_recast_g : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Heq. split; [split; [exact Hwf'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hwf'. rewrite Heq, cells_bytes_length by exact Hwf. exact Hw.
Qed.

Lemma cells_merge44_g : forall m A pre (a b : word) post, rw_cells usegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells usegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H. eapply rw_cells_recast_g; [exact H| |].
  - pose proof (cells_at_wf _ _ _ _ (proj1 H)) as W. apply cells_wf_app in W. apply cells_wf_app.
    destruct W as [W1 [_ [_ W2]]]. split; [exact W1|]. split; [|exact W2].
    cbn [cell_wf]. rewrite length_app, !length_le4. reflexivity.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma cells_split8_0_g : forall m A pre post, rw_cells usegs m A (pre ++ C8 (wz 0) :: post) ->
  rw_cells usegs m A (pre ++ C4 (wz 0) :: C4 (wz 0) :: post).
Proof.
  intros m A pre post H. eapply rw_cells_recast_g; [exact H| |].
  - pose proof (cells_at_wf _ _ _ _ (proj1 H)) as W. apply cells_wf_app in W. apply cells_wf_app.
    destruct W as [W1 [_ W2]]. split; [exact W1|]. cbn [cells_wf cell_wf]. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes].
    replace (le8 (wz 0)) with (le4 (wz 0) ++ le4 (wz 0)) by reflexivity. rewrite <- app_assoc. reflexivity.
Qed.

Ltac merge44g H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C4 ?a :: C4 ?b :: ?post =>
      let H' := fresh in pose proof (cells_merge44_g m A pre a b post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.
Ltac split8g H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C8 (Z_to_bv 64 0) :: ?post =>
      let H' := fresh in pose proof (cells_split8_0_g m A pre post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.

Ltac split_loop H := first [ split8g H 31%nat | (ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z); split_loop H) ].

Section RESETG.
  Hypothesis HTRI : tr_init_stmt.

  Lemma deflateResetG_spec : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells usegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    relro_clean m ->
    deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 ->
    0 <= ds_level s <= 9 -> ds_w_size s = 32768 -> ds_hash_size s = 32768 -> ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DRESET_STACK ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dreset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESET) fc None m (seg_rom usegs)).
Proof using HTRI.
    intros until m. intros ST ZS RC CHK WR HLV HW HH HM0 HGZ STK BEL LOSP MI ->.
    pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
    unfold Z_DRESET_STACK in LOSP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
    unfold Z_DRESET.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. (* 1.4: + sd s2,0(sp) *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST0 : DSTi mm L s) end.
    { lazymatch goal with |- DSTi ?mm _ _ => apply (DSTi_agree m mm) end; [exact ST|].
      eapply ag_blocks_munch; [exact LAY| exact MUf| exact WM| | | | |]; cbn [disjoint_from]; slia. }
    clear MUf ST.
    call (deflateResetKeep_spec HTRI L s ni ai ti no ao to p1 p2 msg opq dt p3 adl resv lo).
    1:{ exact ST0. } 1:{ exact ZS. } 1:{ exact CHK. } 1:{ exact WR. } 1:{ exact HM0. } 1:{ exact HGZ. } 1:{ rewrite E32. exact STK. }
    1:{ rewrite E32. unfold dlay_below in *. lia. } 1:{ rewrite E32. lia. } 1:{ exact MI. } 1:{ reflexivity. }
    subst x2. rewrite E32 in PC. rename PC into STK. rename PC1 into ZS. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. clear ST0.
    remember (RK1 s) as X eqn:EX.
    assert (EWX : ds_w_size X = 32768) by (subst X; exact HW).
    assert (EHX : ds_hash_size X = 32768) by (subst X; exact HH).
    assert (RLX : 0 <= ds_level X <= 9) by (subst X; exact HLV).
    assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia.
    pose proof (cfg_ranges (ds_level X)) as (Rg & Rl & Rn & Rc).
    open_DST POST. open_A GA. open_D GD. rewrite EWX, EHX in GA.

    unfold dhead, u16arr in Ghead.
    pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
    destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
    replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
    apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] x14) as MUf.
    pose proof (wmono_refl usegs x14) as WMf.
    zstep. if_true.
    zs. if_false. zs.
    assert (ELS : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lo_S L LAY) as (_ & Hm8 & _); lia).
    assert (ELs : Z.land (dl_As L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lo_s L LAY) as (_ & Hm8 & _); lia).
    assert (ELh : Z.land (dl_Ah L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lo_h L LAY) as (_ & Hm8 & _); lia).
    assert (EUh2 : bv_unsigned (wz (dl_Ah L + 65534)) = dl_Ah L + 65534) by (apply unsigned_lit; lia).
    zsk. zsk. zsk. zsk. zsk. zsk. zsk.
    zsk.
    zsk. zsk. zsk. zsk.
    destruct (lo_h L LAY) as (_ & Hh16 & _). destruct (lo_s L LAY) as (_ & Hs16 & _). destruct (lo_S L LAY) as (_ & HS8 & _).
    (* 1.4: the walk to memset also passes mv s2,a0; lui a0,0x1; addw s1,a0,1832; add s1,s0,s1 (s1 = s + 5928) *)
    uwalkz (symaddr Symbols.Ubsan.s_memset) (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mhd end.
    pose proof (dhead_LM_cleared mhd L X EHX LENS POST H2) as Ghead.
    clear POST H2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mhd) as MUg.
    pose proof (wmono_refl usegs mhd) as WMg.
    (* 1.4 (UBSan         ..        ): lw a0,level; li a1,10; sw zero,0(s1) clears matches (5928); sw zero,32(s1)
       clears slid (5960, a junk cell); bgeu -> trap; sll; auipc; add a2 = configuration_table; not a3 *)
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (RC' : relro_clean mm) end.
    { eapply relro_clean_munch; [exact RC| exact MU|]. unfold RELRO_LO, RELRO_HI. cbn [disjoint_from].
      destruct (lo_s L LAY) as (_ & _ & _ & Ds). destruct (lo_h L LAY) as (_ & _ & _ & Dh). lia. }

    pose proof (configG_relro _ (ds_level X) RC' RLX) as CFG.

    replace (Z_CFG_TABLEG + 16 * ds_level X) with (ds_level X * 16 + Z_CFG_TABLEG) in CFG by lia. unfold Z_CFG_TABLEG in CFG.
    (* [                   r2] the store at         (sw zero,4(s1) = s + 5932) must not drop CFG (mmap-port's f1b log
       l.815): the state block lies below         or at         and up (lo_s, blk_ok), and the table         + 16 * level
       (level <= 9, so below        ) lies between *)
    assert (DCF : dl_As L + 5968 <= (symaddr Symbols.Ubsan.s_configuration_table) \/ (symaddr Symbols.Ubsan.s_configuration_table) + 160 <= dl_As L) by (destruct (lo_s L LAY) as (_ & _ & _ & DsC); lia).
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    assert (EUl : bv_unsigned (wz (ds_level X * 16)) = ds_level X * 16) by (apply unsigned_lit; lia).
    if_false.
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).

    let b := eval cbv in Z_CFG_TABLEG in replace (wz (b + ds_level X * 16)) with (wz (ds_level X * 16 + b)) by (f_equal; lia).
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). try (replace (wz ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16)) with (wz (ds_level X * 16 + (symaddr Symbols.Ubsan.s_configuration_table))) by (f_equal; lia)). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    rewrite !zx16_small by lia.
    (* 1.4 (UBSan         ..        ): lhu a1; li a5,2; sw zero,180; sw a5,184; sw a1,188; sw a3,192; sw a2,204;
       sw a4,208; sw zero,128; sd zero,152; sw a5,160; then sd zero,168 over the merged cell; the epilogue with ld s2 *)
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    merge44g GA 31%nat.
    split_loop GA.
    ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z). ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold dreset_post. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|].
    split; [exact STK|]. split; [reflexivity|].
    split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
    rewrite <- LM_RK1, <- EX. tr_groups MUf WMf. tr_groups MUg WMg.

    constructor.
    - abstract (do 5 eexists; unfold dsA_cells, LM, clear_hash; dsred; rewrite EWX, EHX; unfold MIN_MATCH;
      change (3 - 1) with 2; change (2 * 32768) with 65536; close_cells GA).
    - abstract (exact GB).
    - abstract (exact GC).
    - assert (EMX : ds_matches X = 0) by (rewrite EX; reflexivity).
      abstract (do 5 eexists; unfold dsD_cells, LM, clear_hash; dsred; close_cells GD; rewrite EMX; reflexivity).
    - abstract (exact Glt).
    - abstract (exact Gdt).
    - abstract (exact Gbt).
    - abstract (exact Gblc).
    - abstract (exact Gheap).
    - abstract (exact Gdep).
    - abstract (exact Gwin).
    - abstract (exact Gprev).
    - abstract (exact Ghead).
    - abstract (exact Gpend).
    - destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
      abstract (constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10|exact l11|exact l12|exact l13]).
    - exact LAY.
  Qed.
(*         transplant2: proof of deflateResetG_spec from live W5R/P/Zg_dresetG.v (EQ) *)
(*         transplant2: proof of deflateResetG_spec from live W5R/P/Zg_dresetG.v (EQ) *)
(*         transplant2: proof of deflateResetG_spec from live W5R/P/Zg_dresetG.v (EQ) *)
End RESETG.
