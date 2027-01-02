(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     the UBSan 1.4 port (DEV draft;           s2,            split-u-r2         ):        's UBSan
   1.3.1 text (below) merged with plain's 1.3.1 -> 1.4 delta (                             over           's relocated
   stage copy, then                        +                       ), each 1.4 step read by hand from the UBSan 1.4
   deflateReset (       , 81 instructions; trap        ; sh zero,0(a3) at        ; memset        ;
   configuration_table        , so the bltu bound is not(       );            v14scope/img-ubsan14.dis). *)
(* zlib 1.4 (unit-d           , Z4 at 1.4 on the G forms): mmap-port's            G text with Zg_dresetG's 1.4 delta (matches / gzhead premises, s2 save, lm_init's new stores). *)
(** * W5V.U.Zg_dresetGG - the U twin (UBSan round-trip image RtImageU) of plain live                     (md5 of record in the unit table),
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5V.U.Zg_dresetGG - deflateReset at every deflateInit2 geometry (mmap-port           ; geometry pin, the
      deflateInit / End family).  Zg_dresetG's walk (deflateResetKeep, then lm_init) with the rep as DSTiG / DSTG plus
      [dszG s WS HS LB] in place of the pins [ds_w_size s = 32768] / [ds_hash_size s = 32768]: CLEAR_HASH clears
      [2 * HS - 2] bytes and stores the last head, at any hash size.  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(** The head's last index as the code forms it ([slli 32; srli 31] of [hash_size - 1]), at any hash size. *)
Lemma shl32_shr31 : forall x, 0 <= x < 2 ^ 31 ->
  Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; change (2 ^ 64) with 18446744073709551616;
                          change (2 ^ 31) with 2147483648 in Hx; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  replace (x * 4294967296) with ((2 * x) * 2147483648) by lia. apply Z.div_mul. lia.
Qed.

Section RESETGG.
  Hypothesis HTRI : tr_init_stmtG.

  Lemma deflateResetG_specG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTiG m L s -> dszG s WS HS LB ->
    rw_cells usegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    relro_clean m ->
    deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 ->
    0 <= ds_level s <= 9 -> ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_belowG L WS HS LB lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DRESET_STACK ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dreset_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESET) fc None m (seg_rom usegs)).
Proof using All.
    intros until m. intros ST SZ ZS RC CHK WR HLV HM0 HGZ STK BEL LOSP MI ->.
    pose proof SZ as (SZw & SZh & SZl).
    pose proof (stg_lay _ _ _ _ ST) as LAY. pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as GRNG0.
    pose proof LAY as LAY0. lay_openG LAY0. pose proof BEL as BEL'. below_openG BEL'.
    unfold Z_DRESET_STACK in LOSP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * HS)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
    unfold Z_DRESET.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. (* 1.4: + sd s2,0(sp) *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST0 : DSTiG mm L s) end.
    { lazymatch goal with |- DSTiG ?mm _ _ => apply (DSTiG_agree m mm) end; [exact ST|].
      eapply ag_blocksG_munch; [exact LAY| lia| lia| lia| exact MUf| exact WM| | | | |]; cbn [disjoint_from]; slia. }
    clear MUf ST.
    call (deflateResetKeep_specG HTRI L WS HS LB s ni ai ti no ao to p1 p2 msg opq dt p3 adl resv lo).
    1:{ exact ST0. } 1:{ exact SZ. } 1:{ exact ZS. } 1:{ exact CHK. } 1:{ exact WR. } 1:{ exact HM0. } 1:{ exact HGZ. } 1:{ rewrite E32. exact STK. }
    1:{ rewrite E32. unfold dlay_belowG in *. lia. } 1:{ rewrite E32. lia. } 1:{ exact MI. } 1:{ reflexivity. }
    subst x2. rewrite E32 in PC. rename PC into STK. rename PC1 into ZS. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. clear ST0.
    match goal with H : DSTG _ L (RK1 s) |- _ => rename H into STX end.
    match goal with H : dszG (RK1 s) _ _ _ |- _ => rename H into SZX end.
    remember (RK1 s) as X eqn:EX.
    pose proof SZX as (SZXw & SZXh & SZXl).
    assert (RLX : 0 <= ds_level X <= 9) by (subst X; exact HLV).
    assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia.
    pose proof (cfg_ranges (ds_level X)) as (Rg & Rl & Rn & Rc).
    destruct STX as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAYX GEOX].
    open_A GA. open_D GD.

    unfold dheadG, u16arr in Ghead.
    pose proof (av16_zlength (ds_head X) (ds_hash_size X) ltac:(lia)) as LH.
    destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat (2 * ds_hash_size X - 2)) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
    replace (dl_Ah L + Z.of_nat (Z.to_nat (2 * ds_hash_size X - 2))) with (dl_Ah L + (2 * ds_hash_size X - 2)) in H2 by lia.
    apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * HS)] x14) as MUf.
    pose proof (wmono_refl usegs x14) as WMf.
    zstep. if_true.
    assert (ELS : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lgo_S _ _ _ _ LAY) as (_ & Hm8 & _); lia).
    assert (ELs : Z.land (dl_As L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lgo_s _ _ _ _ LAY) as (_ & Hm8 & _); lia).
    assert (ELh : Z.land (dl_Ah L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; destruct (lgo_h _ _ _ _ LAY) as (_ & Hm8 & _); lia).
    zsk. if_false. zsk. zsk. zsk. zsk. zsk. zsk. zsk. zsk. zsk.
    (* 1.4: the walks below to the sh (       ) and to memset also pass mv s2,a0; lui; addw; add s1 = s + 5928 *)
    rewrite ?(shl32_shr31 (ds_hash_size X + -1)) by lia.
    replace (dl_Ah L + 2 * (ds_hash_size X + -1)) with (dl_Ah L + (2 * ds_hash_size X - 2)) by lia.
    (* one atomic address for the store's cell lookup (the literal-offset parser cannot split a symbolic offset) *)
    (* (and the state block apart from the head at the symbolic hash size, for the store's and the call's frames) *)
    pose proof (lgo_sh _ _ _ _ LAY) as SEPsh. unfold apart in SEPsh.
    assert (EAL : Z.land (dl_Ah L + (2 * ds_hash_size X - 2)) 1 = 0) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2^1) with 2; destruct (lgo_h _ _ _ _ LAY) as (_ & Hm8 & _); lia).
    repeat ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_deflateReset + 0xa8)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => (try rewrite ?(shl32_shr31 (ds_hash_size X + -1)) by lia); (try replace (dl_Ah L + 2 * (ds_hash_size X + -1)) with (dl_Ah L + (2 * ds_hash_size X - 2)) by lia); (try (rewrite EAL; replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity; cbv iota)); ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z) end)).
    remember (dl_Ah L + (2 * ds_hash_size X - 2)) as AH eqn:EAH in *.
    zs.
    subst AH.
    repeat ((let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s_memset) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail | _ => (try rewrite ?(shl32_shr31 (ds_hash_size X + -1)) by lia); (try replace (dl_Ah L + 2 * (ds_hash_size X + -1)) with (dl_Ah L + (2 * ds_hash_size X - 2)) by lia); (try (rewrite EAL; replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity; cbv iota)); ustepz (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z) end)).
    replace (2 * (ds_hash_size X + -1)) with (2 * ds_hash_size X - 2) by lia.
    assert (DZS : dl_Ah L + (2 * ds_hash_size X - 2) <= dl_S L) by lia.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 2 * ds_hash_size X - 2); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mhd end.
    pose proof (dhead_LM_clearedG mhd L X ltac:(lia) LENS POST H2) as Ghead.
    clear POST H2.
    (* the disjunction was for the store's and the call's frames only; every later lia would split on it *)
    clear SEPsh.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mhd) as MUg.
    pose proof (wmono_refl usegs mhd) as WMg.
    (* 1.4 (UBSan         ..): lw a0,level; li a1,10; sw zero,0(s1) clears matches (5928); sw zero,32(s1) clears slid
       (5960, a junk cell); bgeu -> trap (not taken, LTL); sll; then the three zs below: auipc; add a2; not a3 *)
    zs. zs. zs. zs. zs.
    assert (LTL : negb (bv_ltu (wz (ds_level X)) (wz 10)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by (cbn; lia). destruct (Z.ltb_spec (ds_level X) 10); [reflexivity| lia]. }
    rewrite LTL; cbv iota. zs.
    zs.
    zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (RC' : relro_clean mm) end.
    { eapply relro_clean_munch; [exact RC| exact MU|]. unfold RELRO_LO, RELRO_HI. cbn [disjoint_from].
      destruct (lgo_s _ _ _ _ LAY) as (_ & _ & _ & Ds). destruct (lgo_h _ _ _ _ LAY) as (_ & _ & _ & Dh). lia. }

    pose proof (configG_relro _ (ds_level X) RC' RLX) as CFG.

    replace (Z_CFG_TABLEG + 16 * ds_level X) with (ds_level X * 16 + Z_CFG_TABLEG) in CFG by lia. unfold Z_CFG_TABLEG in CFG.
    (* [                   r2] the store at         (sw zero,4(s1) = s + 5932) must not drop CFG: the state block lies
       below         or at         and up (lgo_s, blk_ok), and the table         + 16 * level (level <= 9) lies between *)
    assert (DCF : dl_As L + 5936 <= (symaddr Symbols.Ubsan.s_configuration_table) \/ (symaddr Symbols.Ubsan.s_configuration_table) + 160 <= dl_As L) by (destruct (lgo_s _ _ _ _ LAY) as (_ & _ & _ & DsC); lia).
    zs.
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    assert (LTM : bv_ltu (wz 18446744073709364767) (wz (ds_level X * 16)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by (cbn; lia). destruct (Z.ltb_spec 18446744073709364767 (ds_level X * 16)); [lia| reflexivity]. }
    rewrite LTM; cbv iota.
    zs.

    let b := eval cbv in Z_CFG_TABLEG in replace (wz (b + ds_level X * 16)) with (wz (ds_level X * 16 + b)) by (f_equal; lia).
    zs. zs. try (replace (wz ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16)) with (wz (ds_level X * 16 + (symaddr Symbols.Ubsan.s_configuration_table))) by (f_equal; lia)). zs. zs. zs.
    try rewrite !zx16_small by lia.
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    merge44g GA 31%nat.
    zs.
    (* 1.4: zs x9 above = lhu a1 .. sw zero,128; the zs after merge44g = sd zero,152; split_loop = sw a5,160 and
       sd zero,168 over the merged cell; then the epilogue with ld s2 *)
    split_loop GA.
    zs. zs. zs. zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold dreset_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|].
    split; [exact STK|]. split; [reflexivity|].
    (* (no cbn on the goal: it holds the whole final memory term) *)
    split; [exact ZS|].
    rewrite <- LM_RK1, <- EX.
    (* lm_init keeps the sizes: the G groups' side goals read them at LM X *)
    assert (EHLM : ds_hash_size (LM X) = ds_hash_size X) by abstract reflexivity.
    tr_groupsG MUf WMf. tr_groupsG MUg WMg. 

    (* the window size the code stored ([w_size << 1]) in LM's form ([2 * w_size]), so close_cells compares syntactically *)
    replace (Z.shiftl (ds_w_size X) 1) with (2 * ds_w_size X) in GA by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    split; [constructor| abstract (exact SZX)].
    - abstract (do 5 eexists; unfold dsA_cells, LM, clear_hash; dsred; unfold MIN_MATCH;
      change (3 - 1) with 2; close_cells GA).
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
    - abstract (exact LAYX).
    - abstract (exact GEOX).
  Qed.
End RESETGG.
