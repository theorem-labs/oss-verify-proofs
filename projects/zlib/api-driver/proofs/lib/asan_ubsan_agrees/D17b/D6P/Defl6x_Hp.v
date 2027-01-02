(*         (Part D, unit E, E15 W3,           ): the P twin of              on the dsl PLAIN image (D6P): the header
   part of deflate() from the status dispatch at +0x1b0 to the call's REACH, over the header states' walks as Section
   hypotheses in W1 / W2's shape (each a (state, returned) pair: body (a0 = strm) to the next body, or to the early
   return +0xdf8; HCRC's next is the block test +0xd24 with a0 = strm, a1 = flush):
   - [chain_H] / [chain_C] / [chain_N] / [chain_E] (reach_x30 for a return, Defl6x_Bp.reach_btY after HCRC);
   - [reach_hdrp]: GZIP_STATE with a record (Defl6w_4p.d57p_blk, then W1-P) or a header state (Defl6x_0p's
     dispatch), into the chain; the model side is Defl6x_G.hdr_x. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1 RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p Defl6_3p Defl6_4p Defl6_5p Defl6_5bp Defl6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6p_calls TrAlign6p Defl6w_1p Defl6w_2p Defl6w_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6w_4p Defl6w_5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M Defl6x_0p Defl6x_Bp Defl6w_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_Hp () := KReplay.lz_vm "##Q4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!x6e:!x6$p_E8M4KEEPI!vc?!|@]!}N@9ds!}I$us!t-y:HCRC_STATE!#4%;4prod!uWn9!tO&GzB!#3|&hcrc!#4%$K!tTA1K!#5wB2!y[\3D6U!}r%x_G7bsafe_f!stfg_M:strat_safe!{J_7RomRead9rom_clearC!}q78eq_ind_r!xA=bool!zr{>set_last_flush!#4&?3!x>D1!tsl6ZIface4Z_OK!~|p5REACHC<!#:,hx_Hp3FXG4Walk3res!xR86!xR%!#9S9x!#?03!s@%3and00I!#9nZ6CatSim6msteps!#>db2DP5DPImg5psegs!#;Temkst!xHe6Segs6p7s6p_rom!xFx4rpcpC!{b;3snd!sC=fstK!~7A2!sFB1I!#>0<0!#4O^9!#=e$Tac6reg_in!tW=list02!#BLeCallee6p6c_clob!~8p8KEEP_via!#AY72eq!#4M]!t>79reach_x30C56Stdlib6ZArith6BinInt1Z3sub!t\:x!#;e3!~T-1C!~Tb<!~T%_trans!#<Sh8live_blk!#IAjx_Bp!vb&btY!s|o7AFTER4y".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Hypothesis TALIGN : tr_align_run6p.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.

(* ===== Defl6p_E8M's, Defl6x_0p's, Defl6x_Bp's and E14's names this file reuses ===== *)
Local Abbreviation REACH := (Defl6p_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8M.KEEP.
Local Abbreviation KEEP_via := Defl6p_E8M.KEEP_via.
Local Abbreviation reach_x30 := (Defl6p_E8M.reach_x30 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_btY := (Defl6x_Bp.reach_btY ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS
                                   AST AFA ASL AHU ARL MEMSET TSB TALIGN).
Local Abbreviation bsafe := (bsafe_f SSAFE ds flush).
Local Abbreviation dhx_blkp := (Defl6x_0p.dhx_blkp ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hd_blkp := (Defl6x_0p.hd_blkp ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d57p_blk := (Defl6w_4p.d57p_blk ROM mem S p zp ds flush ra sp HF).

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* the end of a header state's lemma: its next state's body, or the early return (+0xdf8) *)
Definition rpcp (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else pc0.

(* ===== the header record and the header states' walks, as W1 / W2's P twins give them ===== *)
Variable gzh : gz_header.

(* each header state as a (state, returned) pair, with the model's state function in its terms and the status it
   leaves when it does not return (the same model as on U) *)
Variables (FE FN FC FH : deflate_state -> deflate_state * bool).
Hypothesis FE_eq : forall X, ds_status X = EXTRA_STATE ->
  deflate_extra_state gzh X = let '(st, b) := FE X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FN_eq : forall X, ds_status X = NAME_STATE ->
  deflate_name_state gzh X = let '(st, b) := FN X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FC_eq : forall X, ds_status X = COMMENT_STATE ->
  deflate_comment_state gzh X = let '(st, b) := FC X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FH_eq : forall X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state gzh X = let '(st, b) := FH X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FE_st : forall X, ds_status X = EXTRA_STATE -> snd (FE X) = false -> ds_status (fst (FE X)) = NAME_STATE.
Hypothesis FN_st : forall X, ds_status X = NAME_STATE -> snd (FN X) = false -> ds_status (fst (FN X)) = COMMENT_STATE.
Hypothesis FC_st : forall X, ds_status X = COMMENT_STATE -> snd (FC X) = false -> ds_status (fst (FC X)) = HCRC_STATE.

(* each walk's own precondition, over DI's reference memory and the state *)
Variables (PG PE PN PC PH : (word -> option byte) -> deflate_state -> Prop).

(* W1-P: +0x344 (status 57, gzhead <> 0) to EXTRA_STATE's body, a0 = strm there *)
Hypothesis SG : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PG m1 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x334)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x6fc)) : word) M s6p_rom)
    /\ DI m1 M (Defl6x_1.gzx_st gzh X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).

(* W2-P and HCRC-P: each state's body (a0 = strm) to the next body (a0 = strm), or to the early return; HCRC's next
   is the block test (a0 = strm, a1 = flush). When the state does not return, its walk gives the next walk's
   precondition. The frame is the widest one of the four walks; none of KEEP's or HREGS's registers is in it.
                     , zlib 1.4: plain deflate keeps flush in s6 (HREGS) and saves only s0 .. s6, so the frame is
   s2 .. s5 (EXTRA's 1.4 walk: s3 = left, s4 = beg, s5 = copy; NAME / COMMENT: s2 = state, s3 = len); 1.3.1's was
   s2 s3 s5 s6 s7 s8 with flush in s4 *)
Definition STEPP (pc_in pc_out : word) (F : deflate_state -> deflate_state * bool)
    (P Pn : (word -> option byte) -> deflate_state -> Prop) (st : Z) (a1 : bool) : Prop :=
  forall regs m1 m X, DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_status X = st -> P m1 X ->
    exists R M,
      msteps DPImg.psegs (mkst regs pc_in m s6p_rom) (mkst R (rpcp (snd (F X)) pc_out) M s6p_rom)
      /\ DI m1 M (fst (F X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R
      /\ (snd (F X) = false -> getr R 10 = zw strm /\ (a1 = true -> getr R 11 = zw flush) /\ Pn m1 (fst (F X)))
      /\ (forall r : reg,
            reg_in r (1%bv :: 18%bv :: 19%bv :: 20%bv :: 21%bv :: c_clob) = false ->
            getr R r = getr regs r).
Hypothesis SE : STEPP ((waddr! (AddrP.f_deflate + 0x6fc)) : word) ((waddr! (AddrP.f_deflate + 0x968)) : word) FE PE PN EXTRA_STATE false.
Hypothesis SN : STEPP ((waddr! (AddrP.f_deflate + 0x968)) : word) ((waddr! (AddrP.f_deflate + 0xad4)) : word) FN PN PC NAME_STATE false.
Hypothesis SC : STEPP ((waddr! (AddrP.f_deflate + 0xad4)) : word) ((waddr! (AddrP.f_deflate + 0xc28)) : word) FC PC PH COMMENT_STATE false.
Hypothesis SH : STEPP ((waddr! (AddrP.f_deflate + 0xc28)) : word) ((waddr! (AddrP.f_deflate + 0xcc4)) : word) FH PH (fun _ _ => True) HCRC_STATE true.

(* ===== the chain: each state's walk, then the next state's, ending in the block part or a return ===== *)

Definition res (r : deflate_state * option Z) : deflate_state * Z :=
  match r with (s, Some rc) => (s, rc) | (s, None) => live_blk flush s end.

(* each state's step: a return ends the call's REACH (+0xdf8, reach_x30), otherwise the next state's chain goes on;
   after HCRC, the block part over the state the header states leave (Defl6x_Bp.reach_btY), whose bsafe the caller
   gives through the model *)
Lemma chain_H : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = HCRC_STATE -> PH M0 Y ->
  (forall Yf, deflate_hcrc_state gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xc28)) : word) M M0 (res (deflate_hcrc_state gzh Y)).
Proof using AFA AHU ARL ASL AST FH_eq HF MEMCPY MEMSET SH TALIGN TFBITS TSB.
  ltac2:(KReplay.run1z (kr_t_Defl6x_Hp ()) [] "#%8Hp%1p%2p%3p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<Q1<Q1;g003LS1=Q!ss&!sU&pB1000S1>Q1>g003nS1?g005TS1@p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Ag0088S1Bf2f1f0O<g009NS1C!s],5flush!s[$f4O5S1Dg00:_S1E!tk%;9S1Ff5g00<@S1GQ!ur$<cS1H!u`$!v,$IO1S1Jg00=AS1Kg00=]S1LQ15Q1JO2dO3S1MO2g00>@S1Ng00?Jp,1p!v5%OO3g00@VS1Pf7f6O2Q1Eg00AhS1Qg00BFf4O1g00CfO3p,2PHf7f5O2Q1?!sO%EGS1R!s4$=Q1QO1O2S1Sg00EgS1Tp,3gzhf7!tL$GMS1U!sP-f0g00GmS1V!s_%4S1W!t[$HOg00I]p,3STSp,3FASp,3SLSp,3HUSp,3RLSO5!w5&!v`%f!sf$X!w~%i202YfpB1120g00Jnf9Q!vO&!s%>9!xi%!s$3!s`11!s+'1!s2'2!sD4!s/%3!z7'Y!s~9!s$+3g00L<Q1SQ!vg$g00LZS1ZQ1Sp,2FHf8O1Q!s5$f0Q!v_0g00M:S1[f1g00N_S1\!tD%2g00O=Q!x-$O_S1]O2S1^O4!sd1f1Q!w@+i211bn0112100020!{b$_i221xi232stn2001122000120123121S1`Q!xY$Q4S1ap,2fx!|%Ff=f<Q1GQ1:!vw-!vt8!s//!s%+3!v[1S1b!vr7S1cQ1KO3S1df:f;g00RGS1ef0O1O>i241ppB0124g00S`!w@$!zi'8O2S1f!s9$?Q1EQ1Sf1Q1WO3Q!ys'!ym%!sf%f1Q1`p,5FH_eqf8f3O2S1gO6!sc+!xA%Q!x<-9O1Q1_!vn7!t58,2SHf<f;f:f9f8f7f6f4f3O9g00T<S1hQ!#4w%hQ!#4Z&TVS1ig00U1S1jg00V:S1kg00WGS1l!wl$f>!wG'cQ1KQ1L!s2%O2dO3Q1;ef<g00XNS1mO5Q!sZ'1g00Y_S1ng00[9S1o!uN%!uK%;O1O3S1p!xG4!x82!s2%bO1S1q!w|7r!t^-r!t^+S1sO2f0Q1mO5O3Q1iQ!#7'GQ1AQ1Bf=f0g00[VS1t!u%4O<!st$!#7691O5S1u!sH$E!x1$pg00\3S1v!tT&EQ1;Q1Ff2Q1MO2Q1O!s>,Zg00\SS1wQ1wO3S1x!sT,3!vD$5!vD$1Q14!uq%y!uq'5Q1y!uq$O2Q1N!t`'O1O3!y/%!xW$?g00]3S1zpB0!yC$0000f>Q!uZ1<!w]%{O2O2O2!se'6Q15O1S1|!tw+]OS1}!vE$^\S1~Q1|!tq-3O1!ti-!s7%!wa&!sP2!xL%7O1S20!uK$2!s`-2!s[:1Q!sS'2!sS-2!t0<I!sS%3!sS-3!t$;!sS'4!sS-4!sS$g00_<S25O3!s$+2Q!xF%!wm+f1O2S26Q1Ff@f1O2!wG'i251r!}U$5!vw%O2i261M!~q$6O2i271R!s3$7O2Q!}Y4!y8$jQ1k!|i+?Q1df=Q!|}1Q1nQ!|s1!x<%27!|s'r!#59$28!|'^>f0Q1{!{m&!{Q-27Q!{L7!vz%J!tG&9!{Z/!{G7y!sO&:!{1<zO2O2S2;!s6'!zR&Q1}f0Q!zH9!xX22!s:72!s:63!s:64!s:%!xv/S2<!xy&S2=!uJ&!xs%A!xs/!xn1!xi'!xd%Q!#;TM?f>Q1df<f=Q1e!#8|4;!#8|;O1O!x'$!yo?AQ1df?!yoD>!yo%>Q!ya`@f0!#4,1>!#6a,!yr/>!yr%!xd/!w12C!}2%?!w4A!up>BQ1df@!up12!up5?!up%@!upaA!up4?!#9SD2O5!v1-@!|}53Q!|o<4Q!|aC!vx61Ff4f1O2Q1FfD!{1C!{%OC!w4&fA!{%8?!{%D!x-6DQ1dfB!x-14!x-5A!x-%A!x-aC!x-4A!x--D!wm-A!wm55!wm=6!wmZ6!wm'F!{m%B!wp9!vT5EQ1dfC!vT15!vT5B!vT%C!vT%1!vTZDf1!vT2B!{\E5!{\0C!vm56!vm=7!vmZ7!vm'G!{\;!{TOGfFQ1dfDfE!{T8C!{TD!wx0GQ1dfE!wx17!wx5DO1O3!wu%3!wuZGf4!wu2E!wuE8!wu/!ta1!sd$!x-59!x-=:!x-Z:!x-'J!x-=!v&QHf5!v&2F!v&E9!v&=F!v&9:!v&=;!v&Z;!v&'K!v&9!{0OKfJQ1dfHfI!{08G!{0D!w8NJf7!w82H!w8E<!w8=I!w89=!w8=>!w8Z>!w8'N!w8;!u7==!u7=J!u79>!u7=?!u7Z?!u7'O!u77!yGOOfNQ1dfLfM!yG8K!yGD!vE:?!vE=M!vE9A!vE=B!vEZB!vE'R!vE9!tn9N!tn9B!tn=C!tnW2?Q1FfS!th5!x,OSfRQ1dfPfQ!x,8O!x,D!uv6P!uv9D!uv=E!uvXBQ1FfV!uv5g00`NfVfUfEQ2<fNf0g00adS2D!tz$wO2S2EO7Q1PfVfEO2!u+%SO1!uv+O2S2FQ2DQ2Ff0O2Q1EQ2F!sM%TO1f0O3!vI-!sB,V!sB'!#`w5f2!#`pM!#>O1[Q1dfY!#>O0K!#>O-f2!#>H&G!#>H'!#7/M[fH!#7/'f3!#7$$!xF0f4!x?7N!x?=O!x?L!ziM_f^Q1df\f]!zi2f5!zb>i283Hrg!vv$8i294HDI1!s4$9i2:4Hms!s4%:i2;2HB!s2$;i2<2EF!s2$<f1!xW5YO1!#jV&Zf1f0O4!xd0!x^'!#jx-Q1[f3Q!#kT'Q!#kB53!#kB+!#k=0!y9F!v9%!y91N!y9/!t~,3f2!t~$!yF$J!yFW^fK!yF+!s~,4f3O4!yS6!sH,5f4O!y`8Q!y`=R!y`L!wh0_!wh/7!whL9!whA9!wh^dQ1dfb!wh1TQ1nf2!wP%P!wP+E!wl$!vD5V!vD,S2G!vG3W!vGBS2H!}+WgffQ1dfdfe!}+$!vW$4!vW5;!vWA;!vW;O1O>!}R%!}<%!}6%!}0&5!x@/^!x@/6Q1w!xA2!t`38!t`4!wiDcQ1dfa!wN$S2I!s=+S!|V$w!wm%O!wm0Q1w!wn5U!{4=V!{4DS2J!s6%g00b>!wmH!#Am'ra!wz$p,2HFfffUfdfQf:f5fEf?OC!xdOffU!#qm3!#vy4!#qe%S2K!#qh/2L!#qh+2L!#sH+Qfd!wm'QQ1[f:!wh,S2MQ1]O4O>!#j:FX!tj&!t7$O3S2NfT!|g11!u44!u1'!tz1!sf&O!#[m%S2P!wz&!#5dMg!#[p+Q!uV0=!z@/]O4S2Q!#LL'Pfi!#E2$!yN-1!#iM,Y!tj+RO2S2SQ1N!#6O&QQ!sn$1O3!sa9!$-j&!sf&T!z-$g00cU!u+&H!$$e$2O1S2UO3S2VO!#nq'=2M'pB012=O2i2>2R!s4%>!ySOhfgQ1dfeff!v,0<!v,2!#hyDZQ2NfV!xH%!w`Wi!w`;?!w`4W!w`-k!w`1!wC3W!wC&!vU,!vO'!uA>[Q2NfW!zc12Q!z7-X!uUUj!uU;@!uU4Y!uU-lf2!z722Q!y|%Z!u_1Y!y|32Q!yd$!yK%[!ut1!y7OlfkQ1dfifjQ2Y!#fm;]Q2N!#Ft24!vQ/\!vQUl!vQ;B!vQ4]!vQ-nf4!vQ24!vQ&^!vQ1]!vQ34!vQ/_O!#e|;^Q2NfZ!uc15Q2O!#e`%S2`!ucUm!#ec+!uc1C!uc4a!uc-of5!uc25!uc&b!uc1a!uc35!uc/cO!#duSpfoQ1dfmfn!t}0D!#3?7!v]0`Q2N!#F}27Q2O!#dH%S!#9z$!v]Qp!#dK+!v]1F!v]4e!v]-rf8!v]28!v]&f!v]1e!v]38!v]/gO!#cLWq!#cL+!u'1G!u'4h!u'-sf9!u'29!u'&i!u'1h!u'39!u'/j!x`StfsQ1dfqfr!t{0H!x`8!u}Ns!#b9+!u}1I!t$3!uz,vf<!uz2<!uz&k!uz0!su/J!su5!v<0<!v</l!x?+Pfwf=!t;2=!t;&m!t;<K!t;B=!t;/n!wOQxfwQ1dfufv!tA0L!wO8Pfyf?!u52@!u5&o!u5<N!u5B@!u5/p!t,2A!t,&q!t,<O!t,BA!t,/r!v:O|f{Q1dfyfz!t?0P!v:8!t='C!u#&s!u#<Q!u#BD!u#/tg00d2S2u!#GCBp+01AQ1df~!#An[p+01@!#;o:U!#3N3v!|R,p+01B!#At@v!#At;!#E?$fEQ2u!uR>@Q1df}!#880F!#>T-w!#88T~!uc;T!uc4x!uc1AfF!zg2F!xf&y!um1x!xL3F!xL/z!v&1fAg00dLS2{!#;,1~Q1df|!u_&|!s=+EQ2OfA!s=&}!uvU}fA!uv9S!uv4~O3O<S30!uy,@fEO2S31!u|0E!u|%32!u|1~!u|%S33!sQ0!v#+34O2S35O2S36O2g00dgS37Q1kQ!ud-nQ2Nfj!{D&}fJf=O6Q2{Q30Q36f9!s1$1Q35f5!s1$3Q34!#`2%!s$+i2?3A2!#LI$?i2@4A1!s4&@!sQ$2n2001000010!#WS$000i2A1H!sK$Ai2B3HK!sX%B!sX+1!sX3!sS'C3HD!sS%C!sSED3Hms!s3$D!sS'1!sS<E2M!yJ%E!t#7!#d=$!sR'F2R!s2%F!sR?212A!#V$PeQ1dfcfdQ1e!yS'!#Y|%2MQ1^O4O1O>S38eQ38e!tO$8!s+$:!s+$;!s+$<Q!#[0=v!#[0=f8!#\H+!#[$=!#Zl3v!#Zl8v!$9<%!#Yz%f0Q!#mK%vO2O1Q2JQ1iQ2GQ2H!#RoXg00f4S39!#ZS&f<O2!#9-0X!#\'<Z!#\'A!sV3[!sV@!#NoY!u2-@!u2'!tB-]!tB@g00gC!tDH!#]j7p,6MEMCPYp,6TFBITS!$Zm@p,3ASTp,3AFA!s2$Lp,3AHUp,3ARL!st%SETp,3TSBp,6TALIGNfCfof^fmfZfCf;fC!xq$!z53C!z5,O2O2f>!sL$?fCO2fNfHf5f1Q2EO1fcOX!w0Oof^Q1sfZfmg00hYS3:!w5+CO2!#^]HaQ28f]!#Y,\p!#;U-!tO-FO2S3;!#LY/!#>%>!sQ$!#>%>!v6OqfpQ1dfnfo!z@/E!z@'!v,?cQ28f_!v,]r!v,:HO2S3<!v,-t!v,A<!#[~VdQ28f`!u3&!#[jUs!u3:IO2S3=!u3-u!#[\0!#[R1!sQ$!u3$!#[=]uftQ1dfrfs!x2/I!x2'!ut6fQ28!#pB&!#[5Vu!ut:KO2S3>!ut-w!#[#0!#Zu1!sQ$!ut$!#Z`=gQ28fc!tz&!#ZLUv!#ZL-!tz-LO2S3?!tz-x!#Z>0!#Z41!sQ$!tz$!#YwUyfxQ1dfvfw!wh/M!wh'!uf0iQ28fe!uf&!#YUUy!#YU-!uf-OO2S3@!uf-{!#YG0!#Y=1!sQ$!uf$!#Y$Yz!#Y$-!tV-PO2S3A!tV-|!#Xr0!#Xh1!sQ$!tV$!#XSS}f|Q1dfzf{!w</Q!w<'!uBN|!#XE-!uB-RO2!#K~0@!#X:0!#X01!s`-S!s`$!uN$!#We,!#Li$!#Wh/!#W^1!si-T!si,!#W;Pp+0!#QC$!#R-$!#Od$!v@-U!v@'!t^$C!#W90!#W/1!t^-W!t^,!#Vd/!#VZ1!sX-X!sX,r!u6RFp+01EQ1d!tq$p+01D!u9/Y!#D,/!#V'1!tP-Z!tP,tQ!#U[HJ!tC&H!#U^_I!#6@/!u/,^O2S3B!yk1K!#;F@B!#UPaI!uG&!$4Q$Q!#U?U!v,$!uG:]O2S3C!uG1J!#U40!#U&1!sT$!uG$!#Tm3Q!#Th2!wO&!u6$F!#TW$3DQ!#TZU!uw$!#T]-!u9-\O2S3E!#TO$F!u<,I!#TO$G!u?,!#TE1!sZ$1O3S3HQ!#T0$IO2S3JO2Q!#T'$3D!#8D'wQ28fs!#T''S!#T''FQ3J!#T'%GQ3I!#T'%H!#T'5!vC$?!s+$!#St=!#Ql$!s+$!#ShC!s+$C!sLH!#SZC!s+$!#STC!s+$!#SNCi2G2_!#V1$Gi2H3G11!s3$H!umCi2I3G1!s3%I!#W8>J1a!t9$J!#Taif:!#LF,1O>S3KeQ3K!#Te;!$1C%1020101f4f3f2f0O4!t]ObfaQ1df_f`!$3$+5!#VH11[f6!#\z-!$3$46!$3$>!u6/9!u<5!s+$!wa%3!w4%i2K1d!$>Q%4!xG'K121f0fLf@f<f4O5!w@$<i2L2p!x_%Li2M3HK1!s3$Mi2N4Hfr!s~%N!tP%!#ZpDO4HRG!sZ%O!{8H9!sLH:!tHEP2M!tF%P!#\:DQ2R!sR%Q!sR=i2R1e!v%$R!s+$;Q1fQ1gO6i2S3H!#\z%S!s+$;i2T3HPr!s3$Ti2U3Hst!s3$Ui2V2HK!s2$Vi2W3P!{}&Wi2X3HRG!s3$Xi2Y3HDI!s3$Yi2Z1Y!s1$Z!s+$6i2[2M!s]%[!s+$7i2\5regs!s;%\o").
Qed.

Lemma chain_C : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = COMMENT_STATE -> PC M0 Y ->
  (forall Yf, from_comment gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xad4)) : word) M M0 (res (from_comment gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FH_eq HF MEMCPY MEMSET SC SH TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_comment in HB |- *. rewrite (FC_eq Y Hst) in HB |- *.
  destruct (SC R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FC_st Y Hst) as Est.
  destruct (FC Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_H regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

Lemma chain_N : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = NAME_STATE -> PN M0 Y ->
  (forall Yf, from_name gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x968)) : word) M M0 (res (from_name gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_name in HB |- *. rewrite (FN_eq Y Hst) in HB |- *.
  destruct (SN R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FN_st Y Hst) as Est.
  destruct (FN Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_C regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

Lemma chain_E : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = EXTRA_STATE -> PE M0 Y ->
  (forall Yf, from_extra gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x6fc)) : word) M M0 (res (from_extra gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FE_eq FE_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SE SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_extra in HB |- *. rewrite (FE_eq Y Hst) in HB |- *.
  destruct (SE R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FE_st Y Hst) as Est.
  destruct (FE Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_N regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

(* ===== +0x1b0: the entry status's way into the chain ===== *)

Definition HOK (m1 : word -> option byte) (X : deflate_state) : Prop :=
  (ds_status X = GZIP_STATE -> PG m1 X /\ PE m1 (Defl6x_1.gzx_st gzh X))
  /\ (ds_status X = EXTRA_STATE -> PE m1 X) /\ (ds_status X = NAME_STATE -> PN m1 X)
  /\ (ds_status X = COMMENT_STATE -> PC m1 X) /\ (ds_status X = HCRC_STATE -> PH m1 X).

Lemma reach_hdrp : forall regs0 R M0 M X,
  DI M0 M X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status X) -> getr R 10 = zw strm ->
  hstat (ds_status X) -> (ds_status X = GZIP_STATE -> ds_gzhead X <> 0) -> HOK M0 X ->
  (forall Yf, hdr_x gzh X = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 (res (hdr_x gzh X)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FE_eq FE_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SE SG SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M X HDI HRG HK P13 P10 Hst Hg (HG & HE & HN & HC & HH0) HB HR0.
  unfold hdr_x in HB |- *.
  destruct (Z.eqb_spec (ds_status X) GZIP_STATE) as [E57|N57].
  - (* GZIP_STATE with a record: +0x344, W1-P, then EXTRA_STATE's chain *)
    rewrite (Defl6x_1.gzx_st_eq gzh X (Hg E57)) in HB |- *. cbv iota beta in HB |- *.
    destruct (HG E57) as (HPG & HPE).
    rewrite E57 in P13. unfold GZIP_STATE in P13.
    destruct (d57p_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (SG R1 M0 M X HDI HRG1 A13 A10 HPG) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (Es : ds_status (Defl6x_1.gzx_st gzh X) = EXTRA_STATE) by reflexivity.
    pose proof (chain_E regs0 R2 M0 M2 _ HDI2 HRG2 B10 HK2 Es HPE HB HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  - (* a header state: +0x1b0 -> +0x6f0 -> the state's body, then its chain *)
    cbv iota beta in HB |- *.
    assert (Hx : Defl6x_0p.hst (ds_status X)).
    { unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst, N57.
      unfold Defl6x_0p.hst. lia. }
    destruct (dhx_blkp R M (ds_status X) HRG P13 Hx) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (hd_blkp R1 M (ds_status X) HRG1 A13 Hx) as (R2 & Hms2 & HRG2 & B13 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (B10 : getr R2 10 = zw strm) by (rewrite (Hfr2 10%bv eq_refl); exact A10).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12.
    unfold Defl6x_0p.hd_pcp in Hms12.
    unfold Defl6x_0p.hst in Hx. destruct Hx as [E|[E|[E|E]]]; rewrite E in Hms12; cbn [Z.eqb Pos.eqb] in Hms12.
    + pose proof (chain_E regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HE E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_N regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HN E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_C regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HC E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_comment in HB |- *. rewrite (comment_other gzh X ltac:(rewrite E; unfold COMMENT_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_H regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HH0 E) HB HR0). reach_step Hms12.
Qed.

End Walk.
End FXG.
