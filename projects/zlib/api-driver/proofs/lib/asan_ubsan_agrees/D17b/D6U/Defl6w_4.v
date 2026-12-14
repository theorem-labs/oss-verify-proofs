(*         (Part D, unit E, E14 gzip wrapper,           ): deflate()'s gzip header at status 57 (GZIP_STATE, wrap 2, no
   gzhead), on the set-16 UBSan image:
   - [d57_blk] +0x154 -> +0x264 and [g57_blk] +0x264 -> crc32 (s3 := strm, a0 .. a2 := 0, ra := +0x280);
     [call_crc0] the crc32(0, NULL, 0) call (Crc6u.crc32_null_run6u, frame 112).
   - [gz_hdr_blk] +0x280: strm->adler := 0, then the ten header bytes 31 139 8 0 0 0 0 0 xfl OS_CODE (inline put_byte with
     the UBSan pointer checks; gzhead == NULL at +0x330 -> +0x54c; xfl 2 at level 9, else 4 when level < 2 or
     strategy >= 2, else 0), status := 113 and flush_pending(strm), ra := +0x848. Its state is the model's [gz_st]
     (spec/zmodel Deflate.deflate_gzip_header's stage before flush_pending, [gz_hdr_spec]).
   - [fpret3_blk] +0x848: pending <> 0 -> +0xf4c (the early return), else the block test at +0xe5c. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_4b Crc6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_4 () := KReplay.lz_vm "#%=|C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR!s|g8!s|%_15HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!tu@1!t6_8DSLayout6p_strmI!t8?!{d]!|r@9ds_gzhead!y%83and00C56Stdlib6ZArith6BinInt1Z2le!tey8ds_level!t,y;ds_strategy!t0y:ds_pending!v\<3add!sC=mu!usz>ds_lit_bufsizeC!xf78eq_ind_rC<!#4$hw_43FXG4Walk6gz_stx!#429x00I!#42Z6CatSim6msteps!#9$f6Segs6u8s6u_segs!#5uemkst!tgl7s6u_rom!#=:;4bool00!#4V^9!#5f$Tac6reg_inK!t;<list!#7b3!sF31K!t{A2!t{_7BitsLib2BR!#>noFd!supRZ!#7v|window!t-y7ds_prev!t+}head!t+}strm!w@~_siz!#;Yy<ds_hash!t1%!|0f6BR_out!#@Pg;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#AV&_buf!#?k73notK!#Q2B2!vDf5cell!xyi8p!#6}%!u/<3na!#;i>!sE$1!{Zl6ZIface7arr_len!s~xget!#Lujprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#D6e<DeflBlkApi6u:zsl_outA!#W/kKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!#N_<sub!|]s3arr!#>|x8cs!z0&!uF;6of_natC!#6o;length!tmy:cs_out_!#E0{<cs_avai!|,$!#9d76!#RQ$!yVo<region_facts!y_=pow!#YX=t!#3yg6zp!#Csc!sr'5zp_in!vGo9dsh_flush!s|o8!#A3$_iC4!v|&9micromega;ZifyClasses;rew_iff!z<$!y12Peano2lt!siB5mkrelI!#=k?!#_,34Znat5Nat2Z6inj_lt!#c{72eq01I!tN5:ZM!tY,!sw$!vN$!#kv=!#T,$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#YHA1!sxA=!sx0C!xo<4find!#8o;3fs!#6X,5Lists7ListDef3nth!x;=prod!#]9]3D6S@!#>H,_free3ZRFK!t@A1!uA=snd!#m{@;bv_unsigne!#9%j6uApi5dpu_S!sxo8dpu!#XE`!s{66dpu!#8Rl!sy,za!#H/ip_zalloc!tpuf!tph8zp_zfree!toe!#x%'9frame_img!#jy8or!#j0f!#HB/6zrh_S8!#E'<modulo!tDr9zrh!{9$8!t#r7zrh_PB1!s}r5zrh_O!#56dSlow6_1_free6wf_lbs!txe4DS6u<ds6u!#t_'!#YHd4cell!tjj@!tj/_buf!tnf:fields_nth!#Vmg:dsl_l!s1$!#\5hdsl_vals!#<{'!#<>$4List9nth_error!w$j:!w$$!#|^`!sx1=!sx$!#|Q'!#Y'kadle!#S$}!t,a!#KI6apart_ij!uy_:FillWinMem5!sv$!#A`p:zr_!#Q_$!#QZ<6eq_dec!#9N16Specif7sum!#y\$K!#D,96Forall02I!}q_!#y}$8sidecond!#zs`!st+c_deno!}m`!#{g+3mkE!#E+<app!t5i6NoVa!#i$`!ss,2F!#~\i3F0'K!xOo5!st_!$7+,4expr02!tjp1K!$C8?5Instr;branch_!sX$6!uDp3!tNT1!tNp8!stp=!stp1!xXp3!stf6!#6_$!yLV5!sXT!#uhf<cell_read_at!#]N=9is_nonneg!#V459SatDivModCZ_mod!sP&!sW'!#9b:>pow_po!t#'!#L:7!$CO$!$??<:pow!sf&!#^+?2!#[=D2!#[=H1!tZ<9mod_small!#a{A9and_morph!sOB6eq_if!#{{88!#cO$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#dMDappK!#\s?!#cJ/!w;E5Psatz06!sOK2!tLN1!yJ@3!#d2E8!sJF6!z:E3!z:I3!spE5!t_F5!smE7!smF3!$@rd3rdnC!#8`h2ed!$+rC1!$Yt:?!s<26BvBase=bytes_le_to_Z!~W<4lxor!#rU<ltb!vlF7!#5V75False00!~a85proj2!#IB<ltb_ge!sFAl!#xw<7add_0_r!#IcB1!#Hme9scs!#Hnn=!tj%_of_rev!#p}73and!u2a!t=,7pins_okI!#@ln0!}]E4!#5lJ5!sOK7!}Ekvv!vyi8vb_go!#Lsk8f!sup7rg!su$I!#Dil!#RLf7flat_ok!sqf6sok_ok!#68J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#612!#}[%e!#|qEe!#@XA7!#~j%!#6<<to_na!#4]i8!y]&!zTj;!vE&ound!$Z7v5dfCw4!#MEe9sym!$k|%1!|Qgsentry00K!srm!tfg!u]-!~<g3run!y?j!uZ$!ti%!$g|=N00!#{l@5bv_eq!#4gfregs!#4gj_reg!#86jchang!$M7`!st-sr_pi!$Pc`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#DBd!vF+_log!#Kx[7CatExec6wbytes!#JfRZ_to_le_!sc$!$7c9x01!#~bm<DI_st!~8$us!#pWyput!uH$!t,zset!$_m}:cset!#snq9!t/&Lz:crc32_init!$p$zxf!$rVy7OS_CODE!w>zBUSY_STATE!v8w;DI_!zVd!|]5;!|]%!yEq>!v6'etters@!$%1&!{_t!t7;!vG+!#Wb;eqb!#u=<orb!#XD=e!$RTs>Z_HUFFMAN_ONLY!xMn9HREGS_via!${+;tra!#=Gg6s!$^Gc!#?/+:!$vf$_sub!#pgo9!stp7!y<>o!$~xw8xfl_mach!#Llwgz_s!#7}w7!t$$_x".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation DI_scratch := (Defl6u_3.DI_scratch ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blk := (Defl6u_3.init_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_3.hdr_st_eq.
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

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
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
(*     (             ): ob_sc / ob_sok cut at their first step, so each resulting goal gets its own sentence *)
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_a := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_b :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

Local Ltac run_open fuel dirs rds vbx pvx := run_gen_open HPINS fuel dirs rds vbx pvx.
(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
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
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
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
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)

(* the stops of this file's runs: the crc32 and flush_pending entries, the +0x264 join, the early return and the block test *)
Definition dfCw4 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x260)); (addr! (AddrU.f_deflate + 0xe2c)); (addr! (AddrU.f_deflate + 0xf1c));
       AddrU.f_crc32; AddrU.f_flush_pending] [].

Local Ltac runw pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCw4 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac runw_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCw4 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Hypothesis CRC0 : Crc6u.crc32_null_run6u.

(* ===== the model's gzip header (spec/zmodel Deflate.deflate_gzip_header before its flush_pending) ===== *)

(* the model's own name for it (RefDeflateHdr4.gzip_s3_spec): one delta step from the model's stage, so a `change`
   between the two inside a big predicate (DI) stays cheap for the kernel *)
Definition gz_st (s : deflate_state) : deflate_state := RefDeflateHdr4.gzip_s3_spec s.

Lemma gz_hdr_spec : forall s, deflate_gzip_header s =
  (let s := flush_pending (gz_st s) in
   if negb (Z.eqb (ds_pending s) 0) then (set_last_flush s (-1), Some Z_OK) else (s, None)).
Proof. intros s. exact (RefDeflateHdr4.deflate_gzip_header_spec s). Qed.

(* the extra-flags byte, from the state the header starts from *)
Definition gz_xfl (X : deflate_state) : Z :=
  if Z.eqb (ds_level X) 9 then 2
  else if Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2 then 4
  else 0.

Definition gz_stx (X : deflate_state) : deflate_state :=
  set_status (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) 0) 0) 0) 0) 0) (gz_xfl X)) OS_CODE) BUSY_STATE.

Lemma gz_st_x : forall X, gz_st X = gz_stx X.
Proof.
  intros X. unfold gz_st, RefDeflateHdr4.gzip_s3_spec, gz_stx, gz_xfl. cbv zeta.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm.
  reflexivity.
Qed.

(* the walk's extra-flags byte below level 9: ((level < 2) | ((strategy < 2) ^ 1)) << 2 *)
Lemma xfl_mach : forall X, ds_level X <> 9 ->
  gz_xfl X mod 2 ^ 8 = (Z.lor (if ds_level X <? 2 then 1 else 0) (Z.lxor (if ds_strategy X <? 2 then 1 else 0) 1) * 2 ^ 2) mod 2 ^ 8.
Proof.
  intros X H9. unfold gz_xfl, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level X) 2), (Z.leb_spec 2 (ds_strategy X)), (Z.ltb_spec (ds_strategy X) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.

(* one inline put_byte: pending := pending + 1, then pending_buf[pending] := c *)
Lemma DI_put_byte : forall m1 m X v a1 a2 c c',
  DI m1 m X -> a1 = S + 40 -> v = ds_pending X + 1 -> a2 = PB + ds_pending X -> 0 <= ds_pending X < PBL ->
  c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes (wbytes m (zw a1) (Z_to_le_bytes 8 v)) (zw a2) (Z_to_le_bytes 1 c)) (put_byte X c').
Proof.
  intros m1 m X v a1 a2 c c' HDI Ha1 Hv Ha2 Hp Hc. subst v.
  pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 m X (ds_pending X + 1) a1 HDI Ha1) as H1.
  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 _ (set_pending X (ds_pending X + 1)) a2 (ds_pending X) c c' H1 Ha2 Hp Hc)
    as H2.
  eapply DI_eqst; [exact H2|]. unfold put_byte. destruct X. reflexivity.
Qed.

(* ===== status 57: +0x154 -> +0x264 -> crc32(0, NULL, 0) ===== *)

Lemma d57_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 57 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 13 = zw 57
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 57)] 8%nat
    [false; true] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma g57_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_crc32) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw 0 /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 19 = zw strm
    /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x27c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13 P10. open_min. open_hregs HRG.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 57); (10, EVar 35%nat)] 12%nat
    [false] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 1: ob_sc_b.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_crc0 : forall regs m1 m X (ra' : word),
  DI m1 m X -> HREGS regs -> getr regs 11 = zw 0 -> getr regs 1 = ra' -> ret_ok ra' ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M X /\ HREGS R /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI HRG P11 P1 Hret. pose proof HRG as (P8 & P2 & P9 & P18).
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  destruct (CRC0 m regs SP ra' ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia) Hret P1 P2 P11)
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6u.CRC_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split; [exact A10 | exact Hfr].
Qed.

(* ===== +0x280: adler := 0, the ten header bytes, status := 113, flush_pending ===== *)

Local Ltac gzsc L9 :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | exact (xfl_mach _ L9)
        | unfold gz_xfl; rewrite L9; reflexivity
        | vm_compute; reflexivity ].

Local Ltac gz_di HDI L9 :=
  unfold gz_stx;
  eapply DI_st_status; [| lia];
  do 10 (eapply DI_put_byte; [| gzsc L9 | gzsc L9 | gzsc L9 | gzsc L9 | gzsc L9]);
  eapply DI_st_adler; [exact HDI | lia | unfold crc32_init; lia].

Lemma gz_hdr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw 0 -> getr regs 19 = zw strm ->
  ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 10 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x27c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (gz_st X)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x83c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_4 ()) [] "#FW5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Eg0088S1Ff2f1f0O<g009NS1G!s],5flush!s[$f4O5g00:_S1H!tn%;9S1If5g00<@S1JQ!ux$<cS1K!uf$!v3$LO1S1Mg00=AS1Ng00=]S1OQ15Q1MO2dO3O2g00>@S1Pg00?JS1QO1O3Q!t2$Q1If6Q!t$$Q1KQ11!s%$!v_$RO1S1SO1S1TQ1NQ!sy&T!sy&Q!st%hS1Up,1p!vY%V!s}$g00A4S1Wg00ARS1Xf4O1Q1QO3g00C2S1Yg00CMS1ZQ1Qg00CiS1[f5O1O2Q1ZQ!s2%!t[$!tP$\O2O2Q1YQ!sV'EHS1]f6!sV+!s2$!sV$!u,$^!sV%!sS&FjS1_f7!sS&g00HKS1`Q1_f8O1!v?$g00HhS1ag00IES1b!x2$O1Q1^O2S1c!sG$JjS1dQ!xo$KHS1ef9O1!s5%LcS1fQ1>!s%$fQ!yE$Q!uX$M=S1gg00NFS1hg00OXS1ip,2fxf?!w7$<Q!x4&!s%+1!s%'2!s+'!sA5!{I&jO1S1k!s2%lO1!s$9S1mQ1NO3S1nf=g00P_S1oO5Q!tV'1!tV:2!tS4!s5+kO1S!x\%!tA;q!tA&rf0Q1oO5S1sO3!x-$!|FGQ1EQ1Ff>f0f2O<!s]$!|::1O5S1t!sH$!{/'1!{/'M!tR&uO2Q1VO3S1v!sO9K!vo$!sT&wO2!w_@!wP2!w=>x!sx&yO3S1zQ16Q15O1S1{!|+%R0S1|g00RPS1}f0g00S]S1~Q1{Q1wQ!s/&u!s/'!}R/4O1S20!u$&!sG4!to+!y;%2!s'$2O1S23!sW91Q!sJ%4!sx>jO1S25!sG&g00T=S26Q1{O1O3!s$,S27!|8$T]S28O3S29!w4,3f1O2S2:Q1IfAf1O2O3!#6\$i201rpB1120O2!s$'i211MpB0121O2i221R!s3$!s@$31d!s3$3f8!yeP;f:f9!ye$g00U=S2;Q1h!xT72!s%4!s;'24!vr%<!xV-2=O1S2>!xl22?!yV9!sO5@!tQ:1Q2=!sR1O1S2Ag00VD!u_=O6S2B!v+1Q1cf;f:O;!up%WSS2C!vTM<f;g00XbS2Df:O1g00ZBS2E!s2&[`S2F!s2&]>S2Gf:O1O?!|v'Wg00^\S2Hf:O1Q2H!#6U%!~i&!sG&`<S2I!sG%I!sG-HQ1WQ1b!s?$!#77'O3!y6%Q!#6n6Q1g!x@$!#5/%@Q1nf>Q!#5C$!#4,U?f0Q1ef=O1!#42%!#3n$!#3K$zQ1{Q!{F+!{=%B!{=/!{83!{3'!{-'f0Q!z?%2?Q2@Q2AQ!w~7=f<!w~$Q!wyO?f>Q2Df=O1Q2E!s,%F!s,%G!uD$!we,Q2H!s?%!w`6Q2I!sB%!w[7=!w[9!tvQ@f?Q2Df>!tv%!s,$F!s,%Gf>!tv4>!tv>>!tv;>!tv5!yQGDQ1nfB!yQ]C!yQ%A!yQLF!yQS!w,NBfAQ2Df@!w,%!s,$F!s,%Gf@!w,4A!w,>A!w,;A!w,7!s{-B!s{>B!s{;B!s{3!x$GHQ1nfF!x$]G!x$%E!x$LJ!x$R!v2+D!v2>E!v2;E!v25!s]-F!s];F!s]1!vgGLQ1nfJ!vg]K!vg%I!vgLN!vgYIfH!ul;I!ul1g00a_!#6pCKfJf=!#>d&bjS2J!sY/fK!sR'fJO8!sK%d;S2KQ1h!sB%fJO4!s>%eKS2LfJO1!s5%fhS2M!sM'p!sM,h7S2N!tY+fK!w1$g00iDS2O!sz%g00jNS2P!wL%2OfKg00k\S2Qp,1pO1Q1cO3!#P:$loS2R!uy$A!sw&0O1g00mHS2SQ1@O1S2TO3O1S2UQ!sP'fMf1O1Q!s?%!#Bt&41x!wL$4!wL,!~6'!v22L!v2+K!v2$Q!v,%!s=$fK!u^$Q2LfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!{`GQQ1nfO!{`]P!{`%N!{`LS!#8KR!wE1N!wE+M!wE/O!wE$N!wE+N!wE/O!sV$N!wE5O!w4+O!wE3O!wEAQ!wEH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5!t[,P!tl3P!tlAR!tlD!y1GUQ1nfS!y1]T!y1%R!y1LW!y1S!v{$R!v{$Q!v{+R!v{/!yA%R!v{5S!vj+S!v{3S!v{AU!v{F!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!xRGYQ1nfW!xR]X!xR%V!xRL[!xRSLfU!vf/W!vf$V!vf5W!vU+W!vf3W!vfAY!vfD!tK'X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!x1G]Q1nf[!x1]\!x1%Z!x1L_!x1S!vZ$Z!vZ$Y!vZ5[!vI+[!vZ3[!vZA]!vZB!t61\!s}+\!t63\!t6A^!t6>!whGaQ1nf_!wh]`!wh%^!whLc!whS!vE-^!v4+_!vE3_!vEAa!vE@!sh$`!sy3`!syAb!sy<!w>GeQ1nfc!w>]d!w>%b!w>Lg!w>SOfb!v03c!v0Ae!v0>!sf$d!sfAf!sf:!vnGiQ1nfg!vn]h!vn%f!vnLk!vnUf!uuAi!uu:fV!#VdOifhQ2DfgO1Q2E!s,%F!s,%Gfg!#Vd%g00mjS2VQ1hfig00o3S2W!ti'!#kL$g010AS2Xg010`S2Y!s8$1?S2ZQ1WQ2DfhO1O2g012WS2[!s:/O7!x]$!t''13oS2\!t'-!#xh'2]Q2X!s%$Y!s6%^Q!t+&E!sp%Q!t#&E!t#95;S2_!t#&2]Q!se,F!se1F!se-g016GS2`!sj$Q!#v+&!vh&1SQ2G!sS$6!sQ%7XS2a!sQ$!sH$!sD'!#P?$18gS2b!sA23!sA%:AS2c!wzMjfi!sg'<g01;TS2d!sK$!vs&!uy&!uA&!sQ'5!z/,!#3{HnQ1nfl!|3]m!|3%k!|3Lp!|3S!xJ$kQ!zK3!y;'!xO'Dfj!xO/!s5&!y6/lQ!z2+!y10E!u4$!yp-k!s`6!yk:!s`0F!s`0!yf$l!yf9k!yf&Q!ya%l!yF+k!ya&Q2b!s<2!#6o$!yWNmfl!sb'<Q!yR-k!yR%!s,$!u$$!sL'!yR2!us'm!vU<l!vU1l!vU3m!vU<!s`0F!s`0!vU$m!vU9l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!}#QrQ1nfp!}#]q!}#%o!}#Lt!}#Xo!xd<n!xd1n!xd3p!xd<o!xd1o!xd3p!xd9o!xd1p!xN+o!xd-!s<1!xdTqf!sb+!xd0o!xd%!s,$!u$$!sL'5!|97q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$E!s,%!u$$!sL'5!{UOvQ1nft!{U]u!{U%s!{ULx!{UXs!x$<r!x$1r!x$3t!x$9s!x$1t!wj+s!x$-!s<1!x$Tuft!sb'!x$0s!x$%!s,$F!s,%!sL%5!zq0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$F!s,%!sL%5!z5MzQ1nfx!z5]y!z5%w!z5L|!z5S!wD$w!wD9v!wD1x!w-+w!wD-!s<1!wDTyfx!sb'!wD0w!wD%!s,$F!s,%!sL%5!yQ-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$F!s,%!sL%5!y%K~Q1nf|!y%]}!y%%{!y%Kp+01A!y+S!vw${!va+z!vw-|!s<+{!vwW}f|!sb'!vw0{!vw%!s,$F!s,%!sL%5!x\+bf}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$F!s,%!sL%5!xAHp+01CQ1n!w0$!xG\p+01B!xJ$p+01@!xMOE!xMSb!t1$!vk+~!vkV!t}$!uh%2G!u$,!vt,!s:&Q2E!s0+F!s0+!sX+5!xJ&!tGQC!tL$!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!xGJG!xG&E!xG`F!xG+D!xGOI!xGS!veQ!v?$D!v3&C!tg&g01<dS2!t{$EO1Q1Y!sz&!s6+Q2Ng01>9S2f!t1@!t#&DO1O8!u{$!si%!z$%O!s3$g01?IS2g!s\'O2S2hQ!sK%!#\q/!wQ$!#i/@!xp1E!xp+E!xp+E!xp+E!xpNK!xp&I!xp`J!xp+H!xpOM!xpO!sL%f0Q!x+%G!x+2H!x+'Q!x#IG!x#'!tX$H!x#/HQ!wm=J!#mvB!t`,I!t`RH!t`'J!sd%!t`-I!t`>K!#k%>!yM1I!yM+I!yM+I!yM+I!yMNO!yM&M!yM`N!yM+L!yMOQ!yMW!w^,K!w^RK!w^'!sd$L!w^/L!w^>N!#oaB!tNKL!tN'N!tS$!tN/M!tN>O!#m+<!y+1M!y++M!y++M!y++M!y+NS!y+&Q!y+`R!y++P!y+OU!#3SX!wLKN!wL'P!v{$!wL/P!wL>R!#qRA!vM%!sf=S!#qR:!x21Q!x2+Q!x2+Q!x2+Q!x2NW!x2&U!x2`V!x2+T!x2OY!x2Y!vd$S!vd>V!vdIT!vd+T!vd+T!vd+TO1O5f0!sZ2U!sZ+U!sZ+U!sZ+U!w@%!$E9'!#je%!tb$O1O2Q1aQ2]!$FE,2S2i!w8&!sX/E!sX,!$Fq8!#Y@%!sM-I!sM2g01?fS2jg01A:S2k!tp&VO!v9$!s5$!sW&1S2l!t'/1`g01BYS2mg01C9S2nQ1Wg01CYS2o!sm/O2O1S2pg01E:S2q!sA/S2rO2Q1`Q2mQ!sf$Q!sa%!tA'O2S2sO1S2tQ!s_%!s?/u!t\&ZQ1QQ!so%ZQ2tQ2p!y4,!#L;K\!{G&Z!{G`[!{G+Y!{GO^!#FrQ!yM5X!xL%!y;<Y!y;IY!y;9Q2jQ!y1+Y!y1%!xz2!x03!sO'!xk%vQ!xf+!#yS%wO2Q!x02w!x0,v!x01!uH7Z!uHIZ!uHFZ!uHKZ!uH,x!uH,!s<$S2y!uH5y!uH,x!zPT`!zP&^!zP`_!zP+]!zPOb!zP_!wf$\!wfI]!wfF]!wfK]!wf,z!wf,!s<$S2{!wf5{!wf,z!z->!tw$^!twF^!twK^!tw,|!tw,!s<$S2}!tw5}!tw,|!y]Rd!y]&b!y]`c!y]+a!y]Of!y]_!tG$`!w=Fa!w=Ka!w=,~!w=,!s<$S30!w=4!s9$!w=&~!y42!tN/b!tNKb!tN+31!tN,!s<$S32!tN52!tN+31!xcPh!xc&f!xc`g!xc+e!xcOj!xcU!vl/d!vlKe!vl,3!vl,!s<$S34!vl54!vl,3O!~H2!t/8f!t/,5!t/,!s<$S36!t/56!t/,5!wsNl!ws&j!ws`k!ws+i!wsOn!}XX!vM8h!vM'!vJ,!s9&!#4}2!sE'i!sE&!|r&!sx4!sF&!s&$2!sf6j!sfBj!sf,!wRI20!wR&n!wR`o!wR+m!wRN22!wRS!v+1l!v+Bm!v+,g01F]S37!#6l,D!um$!sg%W!#}1$!v/%!$7d:f0!$7W'!uj$!t&$7i251z!tr$5frQ2ifEO6!st+1o!$8Z=i!su0!$-Z&!tr0E!t7+!tr01!$/W1!th,E!u9$!sq%!tc&o!#?z+fB!tj-20!$0E3!sN'!st/!u^'!tg1F!t6+!tg02!$$i1!tg,!sW$1!tg0l!#;++f?!tg/1!$%W3I!tg2!tM,O7g01G9!zlC!%1b'ra!zy/,2HH!zm&!|z%E!sD$!yj$!s0$g01HRS38Q2]!%/\&pO1S39O1S3:O2S3;O2S3<O2S3=!sn-Qp,1SO2S3>!s5$!$N[$!%&~:!%'+%0O1S3?!zr$!s$0S3@O2Q!t7%AO2S3!~$%Yg01HoS3C!{z$!y|&!{t%1`!z5,2i!sc&O2S3D!tq/!xm+!s[,\!s[7E!s[1_!s[3!wr'!#Tr%!#@H'2!sj-F!sj1!$Jf%O2S3G!sm'!$Jz,!ud'HO2S3I!sa0!%=w'2S3J!sa&!s:'!w#025!vZ%KO1S3LO1S3MO2S3N!t%&OO2S3P!t%/g01IKS3Q!yM$!uV-!s8+Q2uO2S3R!uK+S!sb/JWS3T!sb+S3UQ3C!se$!s;'!|I'l!v70VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]!#8Y$3=Q3]!#7|I8!#7|$26!#7|^27!#7|&!vj$!#7|K:!#7|Q!uO&YQ3BQ3\!uXJ<!uX&:!uX`;!uX+9!uXO>!uXS!uO%YQ3DQ3[!uXJ@!uX&>!uX`?!uX+=!uXO!%3IR!uO&YQ3EQ3Z!uXJD!uX&B!uX`C!uX+A!uXO!%/PR!uO&YQ3FQ3Y!uXJH!uX&F!uX`G!uX+E!uXO!%,$R!uO&YQ3IQ3X!uXJL!uX&J!uX`K!uX+I!uXO!%'qR!uO&YQ3PQ3W!uXJP!uX&N!uX`O!uX+M!uXOR!uXS!uO%YQ3SQ3V!uXJT!uX&R!uX`S!uX+Q!uXOV!uXSSQ3Vg01Kb!#Czd!#C/$!sN%O2S3^Q1Z!s6'Q1K!%LP$3_O2S3`O2p+02B!$cRNp+02U!w#%2D!vA$O!#p3%!s0%F!s0+G!s0&!%;J$!#G/'U!$\8D!t,$O1O2!#Jk-!s8%!$RG,!ss&!$S+8!si4E!si>!$K@8!si4F!si3`!si+!$Dt6!sT'!$Dw+!sR$!sI$!sE-!$?E%!sB8!zq$!$52P2V!uK&!sk+!$8q12!#u`'2!#u`'2!#u`'!sX$!$cKRp+02Z!|~&X!|~`Y!|~+W!|~O\!|~R!xk+W!zKIV!zK4V!y`6X!zK?W!zK4W!si9!zK=W!zK4W!zK6X!zK<W!zK4X!z//W!zK1!sB4!zKWY!uK&!sk+!zK3W!zK+W!zK+W!zK+WO!$dD:!t'$!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!uK&!sk+!w63X!w6+X!w6+X!w6+XO!$d}Rp+02^!~Y&\!~Y`]!~Y+[!~YO`!~Y[[!yT?Z!yT4Z!yT6\!yT?[!yT4[!yT6\!yT<[!yT4\!y8/[!yT1!sB4!yTW]!uK&!sk+!yT3[!yT+[!yT+[!yT+[O!$em8!t%$!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!uK&!sk+!vI3\!vI+\!vI+\!vI+\O!$fEPp+02b!|u&`!|u`a!|u+_!|uOd!|u[_!xg?^!xg4^!xg6`!xg<_!xg4`!xK/_!xg1!sB4!xgWa!t`%!sk,!xg3_!xg+_!xg+_!xg+_O!$g+6!t#$!u\<`!u\4a!u@/`!u\1!sB4!u\W!sp%!sk-!u\3`!u\+`!u\+`!u\+`O!$gSNp+02f!{C&d!{C`e!{C+c!{COh!{CS!wz'c!wz<b!wz4d!w^/c!wz1!sB4!wzW!un$d!sk-!wz3c!wz+c!wz+c!wz+cO!$h14!s}%!tj-d!u-1!sB4!u-Wf!sp$!sk-!u-3d!u-+d!u-+d!u-+dO!$hRLp+02j!z$&h!z$`i!z$+g!z$Ol!z$S!wL'g!w0/f!wL1h!sB/g!wLZi!v2%!sk,!wL3g!wL+g!wL+g!wL+gO!$i#/!sx%!te-h!teZj!sp$!sk-!te3h!te+h!te+h!te+!%6Q%!y1Jn!y1&l!y1`m!y1+k!y1N30!y1S!w'$k!w'/j!w'Zm!uk%!sk%k!w'6k!w'+k!w'+k!w'+!%4&%!tGV!w4$m!sm&l!tG6l!tG+l!tG+l!tG+l!$QrL32!xJ%30!xJ_31!xJ+o!xJO4!xJS!veP30!t_$!v3&n!tg'2e!sB$!$d:0!s6&!$X&K!u^$8!uq$!sd%!yv%O!vi%!$S\;32!$i%M!tb$!xT$!s0%F!s0+G!s0&!xTL6!xT&4!xT`5!xT'33!xTO8!xTO!sL%!$i%&32!wm23!wmQ32!wm'4!sd%!wm-3!wm>5!$i%K34!t`R3!t`'5!sd%!t`-4!t`>6!$i%K!t`$!yM%4!yM+4!yM+4!yMN:!yM&8!yM`9!yM+7!yMO<!yMW!w^,6!w^R6!w^'!s'$7!w^/7!w^>9!$i%i!v:$!tI$9!tS$!tN/8!tN>:!$i%I38!y++8!y++8!y++8!y+N>!y+&<!y+`=!y++;!y+O@!#3SX!wLK9!wL';!v{$!wL/;!wL>=!$i%D3<!sf>>!$eCG3<!x2+<!x2+<!x2+<!x2NB!x2&@!x2`A!x2+?!x2OD!x2Y!vd$>!vd>A!vdI?!vd+?!vd+?!vd+?O1O5g01M8S3a!v+C!#ym=!%[6&!s%%^O1S3bO1S3cO1S3dO1S3eg01NMS3fg01O8S3gQ3e!sV&3eO1S3hO1S3iO2Q3CQ1K!&Fp$3jQ1KQ18O1S3kO2S3lg01OPS3mg01P5S3nQ1WQ3gQ2mQ3Cg01PTS3oQ3eQ3jg01Q6S3p!sH$jO2S3qQ3iQ3kQ!s:&!sw$rO<Q26g01QPS3sO1g01R<S3tQ!s3'\S3uQ1W!s3$S:S3v!s3+XS3wg01T<S3x!s;'TgS3yg01UFS3zQ3zg01UfS3{g01VFS3|!$j6$W1S3}!tf,~g01WTS40Q!s<&kO2S41O4g01X;S4!$CQ$X[Q!t6&Q3{O2S43g01Y=f0f2!uH$|g01YoS44O2S45!y>$|g01ZOf0f2O2Q44O3dg01[;Q1WQ1Qf1O3O4S46i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3lf0i297__arith!s<$9O4O>Q2O!yS%g01[ZS47!t7$Wg01\7S48g01\SS49!s<%O2S4:Q!y,$]3Q1E!z/%2sp!z41O6S4;g01^ES4<!s`%Q1QQ1QO4S4=O4S4>O3g01^eS4?!sF&4>O3!|A%1!$%A$!#Z=%g01_BS4@Q1<f0O2S4A!z+%4AQ3NO2O2S4Bf4f1!&[K%2S4CO2i2:2Hx!}V$:!s+$4Q1=Q4B!}B0D!}B1!sQ$!}B$!|ca3hQ3fQ3g!s/$!|%,1jO1S4D!y>&EQ3mQ!{o1Q3oQ3hQ4D!{Q&4DO2!{b'!{W%!{E$Q!{M&Q!{H&Q!{C&Q3w!z%,yQ!{/$Q3{Q!z}$!zb&4DO2S4FQ40Q41O4Q42O7Q43Q46!y]%!yQ%!yH&4Ef0!y=6Q!y8'Q48Q4:!u%$;Q!xD%GO3Q!x?,G!x?1!$EO+!x1/R!x1%Hf6f1Q4C!#6S%!w{/H!w{0F!w{:g01_l!wq3HPO4!wE$!$L-%g01a>!sK=!$H\,g01bS!sP9Ug01cf!sB81Y!so%g01e9S4I!ug&!ud&!s5'Q!$N>+;O1S4JO2S4KO2!tD$fH!t$Cg[S4L!t$1!s5'Q!sm+hi!{%Sp,2HFO:g01j>S4M!$L5&!%:E&!$OR49!$O;/4NO2S4OQ4NO2!sT4!s%5;!$O~4O1S4PO!$Ko&!shD!s%$3L!sn7!s$%Q4O!v'&jXQ1E!v$/!#4_3p,2HLO8!y}$Wg01knS4!yJ$!}e&R!&e9%1lN!sqPQ4!yk,!sq&S!sq'mg!sqK!$Rr%!$Pt+4Tg01o>!sfQ!$Oq,p+03L!&a3:p+03QO!%$m'=!#AH%R!&]P%3k!&_f$4UO2Q1P!|g$!$r|,!sU32]!sU&V!sU$!yg+!{\%WO1S4X!sd=1\!sd&YO!&bK$!sL9!yC%R!yZ%Z!sY&[!tn&!$;V%!&Q]Lp+03U!#ES%S!#ES_T!#ES'R!#ESN!&:<R!v2/TQ!w_BUQ!wQ$!w<7UQ!w-9UQ!vk<!sg1V!t&=V!t&:V!t&9!wmJY!wm&W!wm`X!wm+V!wmO[!wm^X!vH=Y!vH:Y!vH;!se1Z!se:Z!se7!w,J]!w,&[!w,`\!w,+Z!w,O_!w,^\!v':]!v'7g020S!u/&3HWFO!$nq'!&o0&!&RS'2S4\Q3C!s8,!#=j,9O1S4]O2S4^!#9v$21h!tB$!v?++03\p+03>O5g023<S4_!#s2$3]!$e24LO1S4`!#51$aO2S4bQ3iQ1_!sl$!#Oo$24Dp+03^!t//]p+03?O5Q!t&+^!t&'!tk%cQ3i!#9J+5g025\!sP&_p,1Sg026jS4dg028:!&M+'!t6'pp,1SO6S4eQ3hQ1KQ3KO1S4f!tj$X!sL$O1p+03@Q3pQ1?Q!#J`$3nO2S4gO1g029HS4hQ4gQ4dQ3h!{1$!sQ%1WO1Q4hQ1WQ!t,$O3O2O<!u?,_!u?+fO2S4i!tB0O5!$lH%!s8%_O1!sn$!sb'aQ!sV$f0O5!yI$5f0Q1Qp!zR$6!sM,`!sM%Q1Q!v8$9f!sb$!v~/`p+03B!v~/a!x&51Q12Q22O1S4j!#?}&S4kO2S4lQ3cQ1[!sq$!wF&;8p+03b!t4/ap+03C!t4/b!$kD71!t4&m!t4,!w0$o!t4$!xz$a!t4&<M!sp&!$%8;3b!x%$2[O7!tF,c!$hh84jO1S4p!tA%qO2S4rQ3ig02=\!ss,!tH&?;S4s!#WUbYO1Q3d!#Mx%!s7,!#M}+3O1Q3_O2S4t!#Mz8!s['!sS+p!yE$!s4%O2S4u!t/$_!#Vp&!sr$v!#N?h!t4-wQ!#V9+!t1$x!#NOCt!#NO+!#Pq&dQ2XQ3iO1S4y!uz%3_Q1\O2S4z!#Pq9!uR$4vQ4yQ1\!ut'!sX${!u[c4x!uK,!sy%|!uKDz!#Pt,@g02@PS4}!#Pj%!wq&g02A]!#Vl@~!#Q8$50!#QL&dQ!s:&O2Q!z4je!z43e!z42jO2S51!z4I4u!#^/$Q3q!w<d!ya%~!w1C51!yV5eQ!yN+j!wy%52!yN:!t|&!yN&!yCe3~Q40Q!y8E52!y8/Q4}Q!xT,e!xT,g02C6!#6P%eO1!uC$g02CVS5!&i2'!sC/3S54Q2RQ54O1O2Q!sK2f!sK+5!sK$5O1!#AbI!%2+%3!%2+_3!%2+'3!%2+N3!%2+Y!ui$g!ui+6!#<1&!s>$h!#<11jQ4lQ3c!#<1,7Q1\f0!#<--i!sJ%Q1\O5g02D6S57g02DWS58g02EeS59!su'g02G1S5:!v[$g02H;S5!#ct$~Q1!&YX$!s0$Q4!s9+!$cY&!s=$!#:3+!s5$!$|g+!sD%_!vc&Q26!zH$!'0#-g02HXS5<!s0$IeS5=g02JnS5>O4S5?O3S5@g02L8S5Ag02MFS5B!#jS0!s%[4yO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZQ4aQ3iQ!u?5!sF%[O1S5\O1S5]O1S5^O1S5_O1S5`O4S5aQ1~Q58Q5AQ5ZQ4]!sp&!sM%bO4S5c!sH%g02NTS5dQ44g02Obg02PTS5eQ5bQ5`O2S5fQ!sW%g!sy'dQ28g02QbS5hg02RTS5ig02SbS5jg02U0S5kQ1QO1Q5bO2S5lQ5jQ5fQ5k!#<E'1S5mO2O2S5nQ!sS&O4S5o!t1/Q5h!tS$!sE,p!u%+V>S5qg02WLS5rQ5ZQ3kQ4nO3S5sQ5rQ5fQ1QQ1MO3S5tO2S5u!t#'qQ!sH&BQ!vV%vQ4q!#A\%!'4D$S5wO3S5xO2S5y!ui2XXS5zQ5e!uD$mO2S5{!v;&|!u04iQ!uo&{Q!ub'}!uC/~!sX'p!sa1!t-+kQ2]O1S60O2S6!vj$4S62!t6<61!t6'63!t6-64!t64!y%%f!y%$!sN,5!t$,44!t$$!x3'!sJ,6!ty<1K!';y,67O1S68O2S69!u-&:!u-=9!u-+;!t:/<!v>E1^O1S6=O2S6>!t6&?!t6=>!t6+@!t6/A!t6E3_O1S6BO2S6C!t6&D!t6=C!t6+E!t6/F!t6FjO1S6GO2S6H!t6&I!t6=H!t6+J!t6/K!t6E4DO1S6LO2S6M!t6&N!t6=M!t6+O!t6/P!t64!yn%kQ3c!sN$\O1S6QO4S6R!t'/g02YJS6SQ6QQ!sE%T!v/=kO1S6UO2S6V!tw&W!tw=V!}J%6XO2S6Y!tz/Z!v2B6QO2S6[!t1&\!t1=[!t1&]O2S6^!t1/_!t1,26Q58O1O3S6`O3S6aO3S6bO3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lO3S6mO3S6nO3S6oO3S6pO3S6qO3S6rO3S6sO3S6tO3S6uO3S6vO3S6wO3S6xO3S6yO3S6zO3S6{O3S6|O3S6}O3S6~O3S70O3S71O3S72O3S73O3S74O3S75g02Z<S76!#?,+!#Wp,iO1!s0,f<Q1d!#=S01W!#@:&!s9$jO1f0O3!#?f$g02[LS77!%Fn13!%J\%S78O1S79!%<[&mQ78!s>%:Q77Q2sO1S7;!sD'tO2S7<g02\1S7=!#l'17>Q!%<T%Q!s7&?!s4&4S!$+5&!s+%S7@Q7=p!#mX'7AQ3>Q!sU,R!sU3Bg02\bS7CQ2]Q3:O2S7D!#lg&]O2S7E!tF':!#K<%QQ3;!sl3F!u='!sY$Gg02]JS7Hg02]fS7I!t&%f1!vX$000i2;2Ha!vd$;S7JQ7GQ7H!t6'!t'/!sF$KQ!tl%4!t'$LQ!ta+4]!ta+4^!ta3M!s|&!tL%4]!tL,!tF'N!tF0!sh0!sF$O!tF'JO2S7P!tF-J!tF,KO2S7Q!tI1R!tI1J!tI5S!tI1K!tI3T!yg$!#LT0g02^JS7UQ1Wf!y]$V!#L^Gg02^hS7!$%B$3O2S7Xg02_KS7YQ7X!#LsAi2<4__x1!u-$<S7Z!{w+f0!{o%1!s>$[f0!|0%44O1O1!#MM$i2=8__sat20!s8%=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'5!s8$Ai2B!s8'!t}%Bi2C!s8'!u1%Ci2D!s8'8!s8$Di2E5cstr!#O<$Ei2F4cstr!s4$FQ4Q!~U-!#e+%aQ3kQ2m!#X7$7\O2S7!zB$^O2g02`2S7_!s[-7^Q3f!#f9&!st-O2S7`!yF$!sQ-O2S7a!#fh$!sC3!tK/!}{%bO2S7cO2S7d!tH%US7eQ7`Q7a!s+$dg02a>S7f!s4$`Q3pp-0Q7`O2O3Q3m!w{$W!t3$Wf!zB%!$#`$!$0?$2adS7gQ3C!$-G$O1i2G1y!sM$G!sS%S7h!#6-6!#Zc&!u_,Q7^Q7cg02bBS7i!tF&!s%/38!tR/!s19!sJ$!sS$p!tn%bhS7j!t|+cKS7kQ38!t|&4O2i2H1m!sc$Hi2I1n!s1$IS7lQ2]Q2]!tu&!#4J$mQ7]Q7bQ!tl81a!tlE!sJ$!tl+Q!tg'Q7kQ1a!tb,!t]%!tX'n!x:%Q3rQ7\Q3kg02coS7o!#X>%!s%%2mQ2m!v2;n!u<'mf0O!#SS&4S7p!$0y,S7qOBOBS7rO<O6Q79Q7:Q7;Q7<Q7>Q7@Q7AQ7BQ7DQ7FQ7JQ7KQ7LQ7MQ7NQ7OQ7PQ7RQ7SQ7T!#5P%!z7%s!#5P+7b!#5P'!zN%t!#5P0u!#5P/7b!#5P4v!#5P/7c!#5P2wp-0!w]4~Q3sg02dTS7xg02e@S7y!x{%eiS7zQ1WQ5DO2S7{Q!s?$Q!s:&CO2S7|!s:03!uI$}!s:02!}D$~!s4'YO2S80O3S81O3S82!#T`%fRS83O2!t\%Q7x!si'!tB13iO2S84!s:1dO2S85Q!sv%6O3O3Q83O2S87!st&!s/+!s},!u8%EO2S88!t94!uJ2eO2S89!t-&:!#Vb$!t0$!#9:&!#Vw&!#9B,g>S8;Q1WQ!s+5!#_5%f5Q!#9d$5O2S8<O4S8=f5!sD'O4S8>!s51?f1!sh&!s^%2O2S8@f5!t'0!sA%!ut$A!se/!sM+!sG%4O2S8B!t-1CO4O4O4!#;=&g02g\S8D!#;B6g02h@S8E!#;^8!#;u@hdS8F!tX$!z<%SO2S8G!#jR&@O2S8HO3S8Ig02iGS8J!sO&4jO2S8K!#<A&!#bc?!t/%8K!s|'MO2S8LO3S8MQ8JQ8G!sl&O7S8NQ2SQ3zO1Q!ub9Q!u]VQ8IQ!u/+3?O2S8O!u/OOg02inS8P!vF-!wy$Q!#kM&^O2S8RO3S8SO3S8T!uM4U!uMC!#o>FQO2S8VQ40Q!u6+S8W!t$`!su&!x6'S8X!sug!up'S8Y!suBg02jQS8Z!t9X8J!u0/[!sVBMQ8Jg02k5S8\!vs,2]O2S8]Q10Q39O1O3S8^!w~-_!zMDZ!uM:kXS8`!sB7f7O6S8a!t|B!yY%!tY'S8bO7!tYY!vdH!ww,c!|XG!vA0d!yHa!#4'$X!{J'!~z$eO3S8f!t8$S!th+g!zXc8J!#Iz+S8h!su,!vV98h!sxA7X!{R$!yb$8]Q1<O3S8i!v7-jO8!s$5!#KC:pB012<i2J4__x!#A#$Ji2K4__x!#T0$Ki2L4__x4!s4$Li2M4__x!#m4$Mi2N4__p!#L%$N!#?<5!$DZ&f2Q3@O2f!%}=%1`f4!#76%kf2O2O2!sP,3!#8M%l!#:=$m!sV+1af2Q!+#L$f!$9X$3CQ1Qf5!s0+7O2S8n!s3&6O2S8o!#JI'f9O2S8p!st&9!tL$!%hh&8qQ1Yf;!sB+1af7!#6[%r!sL+Q1YQ!sf/@!s@-!s:$8!y\&sQ1af9!sf&tO2!s\$!tT':O2S8uQ3Cf:!$H_%!#Cc-!s+V12<!s+$J!s+$K!s+$L!s+$M!s+$Nf0Q3G!#X:+!#pQ&!#q2$!+&S+_p+046O1fAfBfYf`fap+01Zp+01^p+0!#uN$mp+03nO@!#Q2$!#P~$!#Pr$!#Pf$!#PZ$!#PN$!#PB$!#P6$!#P&&O!#P<&!sb%Oi2P!s8&1!#P?$P!#PE$!#P=$O4O3O6O8Q1fQ3t!'_/$8vQ8!#u|$HQ1?Q8vO1S8wg02l<S8x!#\m%kQ1PQ1`g02mBS8yQ!#t-$mQ!#t%sj!#t%8Q5<O3Q5=Q5>O4S8zQ5ZO2S8{Q4aO2O1Q3iO4g02nLS8|Q8vf0O2S8}!$9}%Wg02nnS8~f0O1Q8yQ8zQ5`O2O3O2i2Q2bs!||$QO2eQ!#vg+Q5?Q5aO4eQ57Q58Q5@Q5cQ74Q!#_z-!$7}/!s/+f;!#_x%!uY,!#_w&!sI+!#_v'S90!#Lb`ZQ7[f0!$9S+1!ybY!y>%S9!se%FQ4!$Lr+!#UO$92Q7!'JH,!#V6'3GQ3C!sR33O2S94!sE7cO2S95O2S96Q7eQ3GQ93!s+$5Q7f!sT$G!#U`%3G!#U`A7h!wB5!#Q#&!$N}'!#U3$Q!#Pl$S97!w3asQ7uQ7vQ7w!#7?2!#Lx185!#L[&~!#Nt0!'C8%2S98Q80O3S99!#Lg5S9:!$+V'!#L_5=f5Q8CO4S9;f5Q8AO4!#L3'8@!#KE-O4S9<!#_X'!#?V:!#ASY!#<HC!#>R'!#H@-21O2Q8RO3S9=O3S9>!#AW09?O7S9@!#AZ|!#Le%`O2S9A!tD+B!u@G9AQ8HO3S9C!#As29D!#Ase8QQ8eO3Q8JQ9=!th+E!#Aee8Q!su+F!su,j!#@\J!#@T$!#@L$!#@D$!#@<$Q!{j3!#='&4O2S9GQ1ZQ8k!#>R&9H!sF,!{f$I!#=}%1Q1af3!#=u$9JO2S9K!&&F$9L!$J3+Qf5O2S9!#@b&5!#@b$9N!t++O!#@e+MO2S9PQ1af5!s|&QO2S9RQ9MQ1YQ9MQ3Cf5!#>lJ!#>N=f0!$C\,!#><8!#>]+!#>;;:!#7W]O!s+$!#={;!#=s-8wQ!#=f2Q8{Q4]!#<0'Q!#;y+Q!#;t0b!#;t$!#;n;c!#;n0gQ73!#6f_!ye%!$;72!#57'1!#YV,9S!#55B!~rL1!'Sd%2S9T!|>+!#UG+!#JcB8J!#5G+9TO3S9V!#3#&!|nHS9!|V'!|%$f1!|'$f!{D$X!#bP/!zO&S9Y!#o$-!z%/3lO3S9Z!yp^!yd&!}z$y!xS$bO2S9[!s4'fO2S9\!xz6g!xz1oQ72Q1dQ1|Q44Q1|!$mv&Wg02okS9]Q1|Q1Wf0!$UO+Qn010!s#$20000S9^!sJ%g030IS9_!&7X0!#Df&O2S9`!$Ij,9a!sx<O2Q1QO3O1i2R1b!wD$R!tr&28!tr/Q9]!sk+9^!s]+!sX%S9b!$BrBg030fS9c!zVU4wQ7YQ8!yX+6!$C8;!#~$%!ua+O3g031JS9d!yH%!$CV&!uK81Q!uK+eS9eQ!v{8!#rl$9f!v{/gg031gS9h!sz$|Q9gQ28O3S9iQ1!$Zb+9`!zv'!s<0!yR$j!s`'a!s`$!sM%g032BS9kQ!t</!#3Q^p-0!#SL3!#C019Q99!#B_5l!#B_>!#h@/4Q8BO4S9mf4!sF'Af4!#4R-nO4f2!#g\,!#4o/o!#4ob40!#X^,9p!#AqC!#aQf!#Aq,q!#DlZ[Q!#_?96O6S9rO7S9s!t&Z9BQ8aO7S9t!sgC!#8/J4wQ8JQ!#7y'S9u!#[TL!#Av9Ni2S4__p!#<F$S!zi6!#Yo$0O2S9v!s3&4O2S9wQ9w!#AP+6O2S9xf7O2S9yQ1YQ9xf9O2S9zQ9x!}//1`f6!sM%{!#XuK!#A5<N!s+$Sf0Q3AQ3O!#AA1!#:43fWf^f_p+01Xp+01l!#:D$<S9|!#4N$!s+$!#:DYO4O6!#568!x&$9g!#9S=}!#5X+Q9_Q!$xJ09~Q!#59+~Q44O3S:0Q4T!v>%S:1Q4TQ:!vM&S:2g032b!sk2:!#ACc!#9]2!$/l,!{=;!~e,9p!z^CS:4!vE$!yz'!u'$5!xq/S:6!#Vb,fWO2S:7!w~gS:8!x%3!wy%~!wy=:9Q!w|0!sd+!#@%%nO2!s1'!$=r%2S::!sR%!#@;1o!#@;0pQ71!wr~!wrF!#>iU7X!#>i1!x]E;!x]&!$5'$!#>t$Q!#>o&!xf1<Q!xWg!xP-[Q!wR:pO4eS:=!wU-uQ70!#_1%9fQ!#it'4of!&mB%1`Q9`Q1MO2!$ko&3kO2S:>O!$Yx&5!#>{r!#>~6!#[#%}!#Zo$:?O3S:@!$%c$:A!sV=~Q98!$%'7!#?`8>!#?%1!#?k03Q8B!$#N-!#;w;!#|eV!#Zf'HO3S:BQ8JQ!#M9+:C!#Y2GT!#[L/1jO2S:D!#[O$:E!#XD$!#@T'O7S:F!#?=]aO7S:G!#]l\!#?~98O6S:H!#wgD!vkG!u|%!$Su%2S:I!#[B':E!vx+J!#[Be:I!su+K!su,!xt_!%@,%nO2O3S:L!#RW+9TQ:IO3S:M!tA&!swG:M!up+!t0+41O3S:N!u/+OO7!#]Bb!#BP$!#BH;!#vY-0!#\K$:P!#;O$QQ1ZQ9Kf0!#tc&9Mf6!#]0-2O2S:Rf8!#tg'!+yf$S:SQ1af6!#\r$:TO2Q9x!t4,5!v`$Q9{!#4y+{!s^&U!#]y%kO2!#]9b!#C0?!#]G34!#t~1f@!#C60k!#C;%!#8_e1`Q9fQ1QO2g033BS:VQ9fO1O6!v@+!#=Z&ZO2S:!z-%S:X!s_$\!s_$!vW,\!#8R&Q:!%OB%:YO2!#WC5u!#>-0yQ6~!#]?u!#]&D!}6:!#6ILL!#605Z!~=`!~#2!~C&qO2S:[O3S:\!~2N!sf+5wO2S:]!#5/%!~/,^!#^SJ!}R,!}>%1`f1!$$w$:_!}H%S:`!|c,1!y=&aQ1`f2!u5&b!}O+2!t_$!sk&!y=$cO2S:d!#_D6!#f[1f?O3!{]f!tx%!{,%!{F&vO2S:e!tz$!{8+:e!tx%!{,:y!{,1|Q6}!{,~!{,=!#dLV9VQ4wO3S:f!#dLP:g!tu&!#dL+Q9X!#[l+!#dP7:hQ!#d4j!#d%+{!wZ8|!wZ1~Q6|!#c~7Q9]Q!#cX&!#_V%!#c>/:i!s3/j!#cKD!v>$!#cF,9bQ!#`X'!#`C/:k!s3/l!#R8+:l!#`K$:!$2:$!t?&:i!#`K6:!|E$n!s`'j!#`K,Q9kQ!t2/!#HIq!#_x,!#^rD!#^Ef!#]pD!#]6D!#\or!|D+S:o!#\od!#AE;9vQ!#\S$9yQ!#\55Q9{!ya/p!#\<lQ!#[U~!#[U%:l!#VZ=q!#[U-~Q!#WE3:9Q!sJ0!#V{2}O2!#R?:~!#Vk26{Q!#RN-62Q6z!#7n~!#7nr8]O3S:r!#7nQsQ!#7n62]!#7i:t!#7it61!#7i662!wg064Q6y!#7iM2]O2S:u!|#/v!#7dc!s{%w!s{/x!#7_,x!#7_%y!#7I/u!#7_7wO2S:z!s`'v!#7_2w!#7_~!#7_~!#7_~!#7_m!|5'S:{!#7_~!#7_D!yi%|!#7Z~!#7Zux!#7Z=}!#7ZE!#gW=63!#7Z;64!#7Z3x!#7Z05Q6w!$CZ/!%QA%Q1Qf9!$|H&Q!s+$!#}?$Q!$CB+!%Bq`8V!#fv/!#~_BQ!uu$!#~L'4QQ1QQ7^O2Q7_!s1%!$r#0QO2S:~!$in&^O2S;0!#XD$:~Q7tO2Q7eQ:~Q;0!s7%Q7fQ:~Q:~!$B]%:~!$B]D!t6$!$p_&QO2S;1!$BN/!$Ag/!vKC!$XE]V!#R:H!$]k$!$U1+!w9=!vC%QO!%G4'S;2i2T6__sat!s9%Ti2U!s6%!$GY$U!$6w$S;3!$6zLf!$6zE!#oi&!$7#>65!#;@06Q6vQ;1!sv&::!|+$!s[46!s[1:Q6u!#@L~!#@Lr!#WH$67O2S;4O3S;5!#@WP;6Q!#@W667!#@W9;7!#@Wu9!#@W7:!w`1<Q6t!#@WM!v1%8!#?Z,;9!#@Wc!s{%:!s{/;!#@W+;;!#@W$;<!#:N-;8!#@W6;:O2S;=!s`'9!#@W1!t2/!#@W~!#@W~!#@W~!#@Wb!|5+S;>!#@W~!#@WD!yi%?!#@W~!#@Wt;;!#@W<;@!#@WD!sJ0!#@W2;!#@W<<!#@W3s!#@W0?Q6r!#Q3~!#Q3sRO3S;A!#7ZQBQ!#7Z6!$i;$!#7Z6C!#7Zu>!#7Z7?!#7Z0AQ6q!#avN^O2S;D!#6]-E!#7Zc!s{%F!s{/G!#7Z,G!#7Z%H!#7D/D!#7Z7FO2S;I!s`'E!#7Z2F!#7Z~!#7Z~!#7Z~!#7Zm!$BL';J!#al~!#alE!yi$K!#7Z~!#7ZuG!#7Z=L!#7ZEL!#7Z=@!#7Z<A!#7Z3p!#7Z0DQ6o!#rW~!#rWsxO3S;M!#7ZQNQ!#7Z63_!#7Z:O!#7ZuC!#7Z7D!#7Z0FQ6n!#7ZM3_O2S;P!#6]-Q!#7Zc!s{%R!s{/S!#7Z,S!#7Z%T!#7D/P!#7Z7RO2S;U!s`'Q!#7Z2R!#7Z~!#7Z~!#7Z~!#7Zm!|5'S;V!#7Z~!#7ZD!yi%W!#7Z~!#7ZuS!#7Z=X!#7ZEX!#7Z=E!#7Z<F!#7Z3m!#7Z0IQ6l!#Xu~!#Xus~O3S;Y!#7ZQZQ!#7Z7j!#7Z:[!#7ZuH!#7Z7I!#7Z0KQ6k!#7ZNjO2S;\!#6]-]!#7Zd!s{$^!s{/_!#7Z,_!#7Z%`!#7D/\!#7Z7^O2S;a!s`']!#7Z2^!#7Z~!#7Z~!#7Z~!#7Zm!|5'S;b!#7Z~!#7ZE!yi$c!#7Z~!#7Zu_!#7Z=d!#7ZEd!#7Z=J!#7Z<K!#7Z3j!#7Z0NQ6i!#H6~!#H6sFO3S;e!#7ZQfQ!#7Z64D!#7Z:g!#7ZuM!#7Z7N!#7Z0PQ6h!#7ZM4DO2S;h!#6]-i!#7Zc!s{%j!s{/k!#7Z,k!#7Z%l!#7D/h!#7Z7!}a$m!s`'i!#7Z2j!#7Z~!#7Z~!#7Z~!#7Zm!|5'S;n!#7Z~!#7ZD!yi%o!#7Z~!#7Zuk!#7Z=p!#7ZEp!#7Z=O!#7Z<P!#7Z3g!#7Z0RQ6f!$&w/!&@2%Q1\f!$g<&1\!s+$!tA$1\!$&wj4|Q7Y!&FjE!tF'Q1\!$&w1\!%vJ3cO1S;qO2S;rO2S;s!$'=%\Q;s!$'=0\O2S;tQ3C!sC%O2S;u!$'=$!s<+!t&/!#_v$vO2S;wO2S;x!$'^$;tQ;u!s+$xQ7f!s/$t!$'^%;t!$'^E\!&JT$Q;sQ;wQ!%u'^!%t>'7mQ;rQ;v!%t3_!%sZ-;qQ1^Q!%sUM7p!yX$^!$-/&!vY$yO<S;zOBOBS;{!$-2$CQ2]Q!vr%|!%rd+;v!%rd';w!~B1S;}!%ra/;v!%ra3;~!%ra/!sh012;S<0!$/F}!{1,!{^C!%]_/0Q1:O1O3S<1!$/YG!z_3K!sf%2S<2O2!$/q+!s+$T!s+$U!%?SRk!$/W$c!$/W=6Q!$/RAR!#?s0TQ6eQ4{!#4g0QO2S<3Q<3!$/]5T!sf1WQ6d!#E2~!#E2s!x@$4!#E2P<5!tu&!#Uf1k!#E29<6!#E2uV!#E27W!wU1ZQ6c!#UfNkO2S<7!#D5,<8!#E2c!s{%9!s{/:!#E2+<:!#E2$<;!#?%-<7!#E26<9O2S<<!s`'8!#E21!t2/!#E2~!#E2~!#E2~!#E2b!|5+S<=!#Uf~!#UfE!yi$>!#E2~!#E2t<:!#E2<<?!#E2D!sJ0!#E22Y!#E2<Z!#E23b!#E20\Q6a!#7Z~!#7Zs|O3S<@!#7ZQAQ!#7Z6!-re$!#7Z6B!#7Zu[!#7Z7\!#7Z0_Q6`!$/RN\O2S<C!#6]-D!#7Zc!s{%E!s{/F!#7Z,F!#7Z%G!#7D/C!#7Z7EO2S<H!s`'D!#7Z2E!#7Z~!#7Z~!#7Z~!#7Zm!|5'S<I!#7Z~!#7ZD!yi%J!#7Z~!#7ZuF!#7Z=K!#7ZEK!#7Z=^!#7Z<_!#7Z2!&Y8%Q:=g033cS<L!sB%O2O6!s$mg034DS!'&E'!tZ$!&Zc%aQ75O3O4S<NeQ<Ng035QS<O!sB$!u2'kQ8zO3Q!&\H1!&[O'!&\5+!sA+!&\u&!&]['!&^9'!&^a+!sS+!&_F&!&`%+!sA+!&`q&!&aT+!sA+!&bD&!&c#+!sA+!&co&!&dR+!sA+!&eB&!&e}'!&fh'!&g=+!sS+!&gw&!&hZ+!&_<'!&iJ'!&j,'!&j`'u!sS4!&l['!&mo'!&nQ%Q5a!xp'!%}]+S<P!%}l-!s$YS<Qf0O4Q!xb+kQ8zQ<QO4S<ReQ<Rg036eS<S!zy$!'9:&nQ4UO2S<T!'BK=nQ4VO2S<UQ4XO3S<V!sG6YO2S<W!/&%$<X!sG6[O2S<Y!':K1S<Z!sQ51uO2S<[Q1PQ1Q!sL%\!sL6!'G[$T!'GN$<]O2S<^!tN&_Q7HO2S<`O2S<aO2S<bO2S<cO2fIQ<SQ<VQ<cfE!s1$XQ<bfA!s1$ZQ<af@!s1$\Q<`p+03h!s4$_Q7Hp+03gQ1N!&EL$!&ER%!td+!v^$!~l$:!tm%!&+0sk!&+0F<dQ5ZO2!x31<U!tj&<dQ5BQ5[O1S<e!sL4W!sL-vO2O1S<f!sG0Y!sm1\O1S<g!sm4[!sL-!$`1'!sI1^Q!t$$7HO!&~T'O2S<heQ<heg037@S<iQ<d!xW&~!'<e$g038NS<jO2S<kQ!'_x$<jQ3kQ5ZO!}n$!s=/2]Q<e!s=51\Q5v!s=54ZQ<g!sT6M!&i|+!sB4T!sp%26Q<k!wZ1S<lO3S<meQ<mQ<SQ1YQ3>Q3Cp,!,#V5!s%~!s%H4PO1!s$?S<n!sGA!s$CS<oO1S<pO1S<qO2S<rO2S<s!x~$!#gD&4WO2S<tQ3CQ4WQ!sM%!~d$!#^v$YQ3^!v^$!|D&3!xs$wO2S<x!sG'JQ3C!|W,!si%yO2S<z!sH'!&0?0!sH%{O2S<|!tZ0!|}%l!#GQ$}!s|$!s8'Q1KQ!uD%~O2S=0O2S=1!#3r$=2O2S=3O2S=4O2S=5O2Q<SQ3>Q<rQ!&m+4!,5<%S=6O1S=7!tI&2mQ=6!s>%8!#Gc[Q!%YbW!%OZS3O6S=9O7S=:!#Ff+h!#EeGNS=;!#EM&!%JJ&!vj$<f!ur$=Q9I!#Dk3NS=>f0Q3Ap,1S!,4q$!%?^f=7Q!w2~!w2P=9!#I}@!%V^$!&20+=?O7S=@!#T#K!'@c'!{a$=!$SA'=B!w|KC!w|+f1Q1ZQ:P!&,g$=DO2S=EQ3Cf!|g&=F!x/7Gf0Q3>!x/pO4Q<SQ<vQ=5!s/$tQ<u!xC~!xCT!w[@!%Jj%NO2Q!%Kz-Q=9!%YB,!#onDg039\Q!%W&/JO2O3S=H!#YPNNS=I!}M04Nf0O2f!'iC&QQ2gf1!&uW$=J!#Ya5NS=Kf0Q3<!'eX&23!}Z~!}Z~!}Z]!#]v%!&:`+!x5I=HQ40Q=A!wuRL!}F1f0!&ON&3CQ=J!}@$!wk7Mf0!xM%!wn$O2S=N!wxq!}K&xQ=!s/$3^Q<w!x4_Q=;Q!#8L$`!'LT'+01U!yt~!yt~!ytc!'Sj'!ytK!#8J%~!ytRO!yt5_!yt&f!'P6$!ys7Pf0Q3^!wmt!yi&zQ=3!yi$JQ<y!yii!%}7,+01[!yj~!yj~!yj]!%h&'8LO3S=Q!#?J1RO7S=S!y~+!#>jLT!#>j1!%gf$!&]b&S=UO2S=VQ!#>g8Wf0Q3J!w_u!y\&|Q=!#Hl$GQ<{!y\iH!&Eg/_!y\~!y\O!#fW/!&RX+!&Qq~aQ9?O7S=!#k&D!&OAC!&NaD!&N4,=B!#j1a!%op&!vX6HQ1Yf6Q9LO2S=YQ9OQ!&Lc$3Cf5!#<T0!#iyT!&d'7!&Ld77!&Ld1[!z$$p+01op+03np+03oO;!z7e!|4%=1Q7H!|=$}Q=0p+03d!zPb!#n+5!%~B0g03:?S=Z!s1&h!sH$^O2S=[!'$k&cO2S=\O3!&?B6!{F+!&?949m!&>w-!s20!&Ln,!&?M&9n!sH/!%~|G!&;u9r!#6{AQ!$9P39O1O3!#6}']!%|CD!%}f\cQ!%}KF!&s^,!#PpL~O2!u:+^!#tXfi2V4__p!$FF$V!yc:Yf4!#@'$!'zS$Q1YQ9G!%z2&9G!%z$,3!%uo%af4!yx&_!#@g$4!u2$!#t{^!s+$V!%yJ'4\!~4DfK!~,+!~$%!}{j!#h{5!#Ye%g03;QS=`!#h}%o!#h}tl!#h}F=aQ5YO2S=!'8W%=bQ<!%rL%!#_w,=`Q=aQ5[O2S=c!sO&c!sO>\O2S=!'vJ%=d!$kb%!sO7]O2S=!'oe%=e!sx>!y7$f!sO&f!sO>_O2S=g!sO&g!{m%2!#i_2=heQ=heg03<[S=iQ=a!#iZ%3nQ1WO2S=jQ4<!$I4%5YQ<qO4S=kQ1~Q!s@0[!s@&l!s@4\Q3jO4S=m!s@4]!sZ&n!s@4^!s@&o!s@4_Q<~O4S=pQ26Q=jO1S=q!#ie/=rO2S=seQ=sQ1NQ7HeQ7HeS=tg03=jS=u!y}%40!y}um!y}FQ=qO2S=veQ=vQ<Sg03?9S=w!#u|%o!tk&1!tkun!{jHxQ4<g03@GS=yQ1|Q5sQ28O4S=zO4S={Q1YQ!t{-!sU$Q!sP&x!sP&|O4S=}!sP?t!sP&~O4S>0!szA44O4S>1O4S>2!sP?rQ!'kN$1KQ4pO1S>3O3S>4!sf&5O4S>6!sfB!'hY$!$2T%3S>7!sc&8O4S>9!scE!$'W%2]O3S>:!sc&;O4S><!scD2]Q67O3S>=!s^&>O4S>?!s^D67Q1^O3S>@!s^&AO4S>B!t{E^Q3_O3S>C!s^&DO4S>E!s^D3_Q3jO3S>F!s^&GO4S>H!s^EjQ4DO3S>I!s^&JO4S>K!s^D!+TL$3S>L!s^&MO4S>N!t>Ek!'vw$>O!s^&PO4S>Q!v6E\!'nK$>R!s^&SO4S>T!z8D3kQ2!z0$U!s^&VO4S>W!#qE$>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>e!#qw$!#8,$:>O2S>fQ1ZQ4oQ4KO2!#r25!#u~$2S>gO1S>h!#r2+>g!s>%i!#Uh~!#Uh5!#qP,!#gkD!&3L,>j!#U;I>k!tj&==!vG'!v_$l!#U&5>m!#qt-2!~M$n!#@udS>oQ>hQ!vzE!#Tc,!w--!vz]!#q-I!&8L%i!#_bO!vt'EQ1ZQ:a!'`a2<!#PA+>!vn0p!vne!#DV%!#{P$`Q8yQ=x!&>i$>q!$N'$>rO2S>s!#Go$Q>q!&BM$!&xC$eg03ASS>t!s\$sO2eQ1|p-0Q4?!}r&=zO3g03B^S>u!~;07!sG-S>vO4Q!sl%>vO2!$<],101eQ={eQ<SQ=}Q>e!}[,4!tg$w!tg&!#=7'5w!tm&S>x!yAI!}=~!}=E!#_v':[O3S>y!}K+z!}KK{!}K3!&=V$qO2S>|O2S>}!}U7~!#d:4]!#]\fS?0!}W~!}W>S!w<J!w6+!&B+%!}b+S?1!w9J?2!w9'V!z<%f!z5/?3!w66?4!#ci4]O3S?5!w9e!}z9vO2S?6!xv%?7!#Rh&Q?6!ty,O2S?8e!}/&5x!}u7|O3S?9Q!}s;!sE$:!}s+?:!}s6}!}j$>0Q>d!$t]&!&uq3nO1O2S?!#H`$YQ=<!~4'!sP4o!sP%<!#U#$!',R&0125!~x,?;O2S?=!uh';!sR,S?>!~rb!#W'2!$Pz~!$Pz~!$Pzi!#4s$!&r,+??!$Pz~!$Pz7QQ!&q=~!&q=-9!&q=-\fcfd!}}$p+021p+041O<S?@!~/eS?A!#6Be1!#eN;Q=\!&}B7?B!#e%79;f2!'@k&!&|^+?C!#mkd!#mLf!#8<E9T!'=g5?D!#9#N9V!&_D+!#9#+E!#n@|!#n6'!#5_&f4f5O2S?F!#4|+!{NX!#n?L9!#n?1]p+01a!{T+0O:S?G!{TeO4!#7L&QO2S?HQ:VQ?;O1S?I!,\A$!#:x2fO2S?J!sU&KO2S?L!#89&J!#89-MO2!#:{'t!#:{6~O3S?N!#:{;!sE$O!#:{+O!#:{4>0!#:{$2Q>cQ!$I1$>wQ>xO2S?!-E/$ZQ4q!&Z]$?Q!$d9$g03ChS?R!tC+1PQ4rO1S?S!&-A$44O3S?TO2!~c_Q!$C]q=R!#mQ-!sM9>zQ?1!#LcDS?UQ!#=~'=U!#e1$>}Q?3!#Le0S?V!&\'-+01]O2!z-eQ<SQ?QQ?TQ!%,@B!#OP@[Q8JQ:]!~k&!ui;Q?Q!&4j'?Wg03DhS?X!xj+4rQ3iQ!#GZ~!#GZk>y!%%j$?Y!#RAUS?Z!#GZ1Q>|Q3k!#4x2!#GX,[Q!#GCfQ3fg03F=S?\!'UK&!,3g$1!$hu+3kO2S?]!+[I+?\Q2mQ1Zg03FWS?^!s`+!sX'4u!,3kk!$kt$!,3`D?]!y^'O4S?_Q1!,3%&4r!,2z-1`Q4rQ7\O2S?`!#IY$af^f1g03G9S?b!s[-@Q1!$MX$?cO2S?dQ3CQ?cQ?`O2S?e!}M%!s<+!s~%!&pY&S?fQ7eQ?dQ?e!sJ3!%:V-kO1S?gO2S?hO2Q7gQ?dO1!%;z@?cQ?c!%9Q%!tg%iQ?`Q?h!%;79`!%;7E`!t>'!+0D4`!+0D9?j!vB$r!,9N&rO2Q7\Q?gQ7qOBO<O6f0O4S?kQ?f!#aS44!$Ws$2S?lO1S?!&aF$QQ2mQ?!$V$$?n!$3HY!u0%!z03!&p8E!$K6U>yQ!'$0-!sSA9TQ40Q?!%dO'7S?o!#9#B!$#GB!'%V/?p!tOG=Q!tO-q!#BxH!ya'!#?Q$`f0!#S<%rf1!$@M&1`Q?!{e/!$\~$Z!'O~%?tQ3Cf2Q:!%w29f0!||&=O2S?!/cI+f;!#Yifi2W3Hx!~{%W!{,&!,>J%O8!#~I&?8!s+$!#?j%Q!#?e0?7O1g03G`S?vQ2gQ5w!&pU$1S?w!#?w%O2O2e!#Aa15xO4!#B43>1O3S?x!#B4:!sE%y!#B4+y!#B452!#B4$6Q>b!#B4%!|N%4!&t1'p,1SQ>3!#Wo,z!#50&a!s>$S?{!ua84bO1S?|!#BH-}!#BH~!#BHU?O7S?~!|J`!#b:1!$U<%aO2S@0O3S@!#9d&S@2!#^mI!si%!vx$@3!#Lw1!#CyE@4Q!#Cy+DO2S@5!#IQ-f1!tl&6O2S@!$cf$`f1!xP/!#DH/@8f0!#j%+2S@9!|UeQ<SQ?{Q?}!#=f`@0Q8JQ@3!#=fC{!#DF'@:Q!#DA-bQ3i!#i0~!#i0F@2!#C^I@;!#hM+@7!#CN5@<Q!#rWf!#rT~!#rTc!|4%@1!#GG$@=!#GGV@>p!#re-1`Q@6!#GG?@?Q!#r`fQ!#Dz/b!#Dz2b!#Dz$@@O2O2S@!,c\&Q!#Dx+b!#C,$@B!#D4%@@O2S@C!#Dn$!s<+!sr%!#</'@DQ7eQ@BQ@C!sJ3?gO2S@E!#D^$@BO!#D^G?iQ@@Q@E!#DS_?j!uw$b!#Cz&bO2S@F!#C}6@GQ@DQ?mQ!#CN~!#CNk@1!#CNS@=!#A}+@H!#:&B!#ByH:B!sz-I!#By[aO2S@J!#By/@J!yp-KQ1YQ!#Bp&!'3i$!zP$L!sE%M!#B}7?up,1Sf;O3S@N!|ce!s+$!#Bj;!#]j->q!uH&O!#qY'>q!#;>-!uD$!#@Z8@OO1Q!#C8$>3!+0R%S@P!#C8=>4!#C865O3S@Q!#C8;!sE$R!#C8'@R!#C856!#C8$9Q>a!#rC%!#r''!#r--?<!%DG,@S!uY-!v/&!sC,T!ui240Q1Pf0!uh+!%<L+!um%U!um-!w7$!#ro$YQ!#rg/!t-,V!#a\$@W!#4W%T!#G@8;O!-]y'!#D_&@X!#D_`!#kfD7|!#kf+S@Y!sE,86!s:&Z!s:&!s/,Y!s/4Z!s}3!+Tz-!+TX$Q!+VS,@Y!#ly+!s$1S@[!#4P'!#leE!'A'U!+'P%!+QuIMQ8J!'ip+O7S@\!#m<B!tc]!$ve+!sSA>!tc4]!#oCC!#x]~!#x]'!#q=~!#q=+?!$`,DU!#9=C?!w&A:f!#q60@^O7S@_!#yh-!#qGy4MQ!+H?$8k!+H1$S@!'Fl,4!#9X%a!${B&9Kf4!sL%bQ!'fI$!s3$cQ8n!s%$!+G}/6Q1af8!$VU$@d!+Gc'S@eQ1YQ8u!sM&:!+H$-S@f!s=&9!'Qb$@gQ1af:!sl&hO2S@i!sb$!#Mz,:f;O2S@j!#9_'@!&'=-@k!#N#2!s+Y!#t$rfDfE!#|[0!#t2-!#_R$@S@l!#=KdQ<SQ@TQ@X!#Og`!%s2%w!#OgB@T!#Og+m!#Og-?;!#h>'!#~Gs!#}y,!#}W~!#}WN!#3@,@^!#|?~!#|?/?!&ee-@n!#|>cQ!#{QfQ3fQ!#nf,!+E;'!u&$!#@~&!u+,o!#np4Q!#nk8!s95!#nui!{LEo!#nu,@p!#Py+?<!#Py1?<Q2m!uj+1S@qO2S@rO2!,q1$:!#Q'-!$7~340!v1%s!#QC%t!#Pa+@sQ!sq%uO2S@v!#Cu%!sG1!vs-w!#6^$xQ7eQ@tQ@v!sR4!#PB,!s]&1S@yO2S@z!#Qk%tO!#QkKuQ@z!#Qkb@sQ@s!#Qk%@sO2Q@qQ@y!&'YQ!y97S@{!#RS+Q@x!#RP^!$kG6!s%%!#F+&9lO3S@|!$3J2@f1!+1k=6!+qi%6O2S@}O4S@~f6!sP'<f6!$3x,A0O4SA!'qY+SA2!#Stv!$DP+DO3SA3!#T&S!sg%A3!'Z>$A!&#I'7SA5!#CsC!#gS[!+Mf%m!$q@+A6!$rOH!tAb11Q1LO1!tF-7!%I{:9O6SA8!'rWg:D!$77+P!s7$I!&{Q$A9!tV+:!t6a!$Xu$D!su+;!#F~Cp!y5M7XQA9!$xH'O7SA<!#<&&SA=!#</Zi2X4__x6!s4$X!#<=%B!'qb<1!#Z9-f3O2SA>!#Z8/A>!#6Z,A?O2O2!$B\%!#F{'MO2SA@Q9Q!#;-%!+h}$AA!t$%f5f6!sv%6Q1`f5Q8rO!'qD?SAB!#=LKX!#=R$!s+$!$C@?<O!'q[-?u!#Et+;p+01`p+024p+043p+044O=SA!#=u$!#\4z?HQ!$:}'YQ!$:_/!w5,D!#YV,!#X-:KO1Q!#Y2/!#[y37!#[y68O3SAE!#[y;!sE$F!#[y'AF!#[y59!#[y$<Q>`!#x3/@V!#Kg'?;!'M<$AG!#[p1!#:B%!sC%H!#^[8V!#ZX4AI!#ZXs!#XiO!#WND!#V3~!#V3~!#V3~!#V3@!#7&F!'f''AJ!#V`Ar!#qq07SAK!#V]~!#V]%@`Q@bQ!#Uv-@eQ@fQ!#Tr1@k!#Ti-!{c%L!#Td~!#Td,Q!#ShjAHQAI!#KBf8!$AqCAH!#Sh'AM!#Sh-@V!#Fm'!$Zl~!$Zl~!$Zl~!$Zl>A!'4g~!'4g8QQ!'o@o!$YXf!#Z4~!#Z4~!#Z4W!#GtFfQ4w!$X,2ANO!#Zl~!#Zl-@n!#A-+!#Zi~!#ZiM!#X:-@S!#X:1@S!#W:$AO!#X,7@w!#Wm$AP!#Vx,w!sY&QO2SAR!#AB$!sG2!uz+O2O2SASQ7eQAPQAR!sO3@yO2SAT!#WU$APO!#WUJAQQAT!#WUcwQ@w!#WU&w!#WU'!#Vj/AS!#Vjw!#V\,!#USxA4!#UEZ4!|P$!#?_,!#6r,=!|Q`!#O-NA?!#N}0?!yj1Q!#MsZQ!#L~~!$&41AD!#J_+J!#A]%V!#J_,!#JO9AD!$#B'2]!um-1SAW!#M6>:!#M66;O3SAX!#M6;!sE$Y!#M6+Y!#M65<!#M6$?Q>_!#M6/AG!#M6-67O2SAZ!#M60!%9b$2SA[!u`9G!#M15\!#M1~!#M1~!#M1~!#M1~!#M1~!#M1L!'{U'A]!sVA;5!#M13^O!#M1~!#M1OAL!#M1-!{c%_!#M1~!#M1w[QA\!#ysa]Q8JQ;4!#M1C[!#M1+`!#M1-AG!#M1~!#M1~!#M1~!#M1H]O!#M1~!#M19|!#M1~!#M1~!#M1~!#M1~!#M1Rr!#M16aO!#M1~!#M1-!$$z$2]O2!#M9~!#M9c!#~?%]O2SA!$PS2Ab!#Li%cO!#~K9@s!sa&d!#MO%e!#L]+Ad!sd&fO2SAg!#D2%!sG1!#MO1hQ7eQAeQAg!sO3!#MO$i!#MO%eO!#MOKfQAi!#MObAdQAd!#MO%Ad!#MO9h!#MO~!#MO|!#{;'8]O3SAj!#M]Zj!#M]2k!#7F+!#M]~!#M]0!#uP$!zQ%l!#Mh0l!#Mh~!#Mhz!#qI,J!#B<%m!#Mh-!#K-9V!#Mh'67!+J8$1SAn!#Mc>=!#Mc6>O3SAo!#Mc;!sE$p!#Mc+p!#Mc5?!#Mc$BQ>^!#Mc0Z!#Mc-1^O2SAq!#Mc0!%_g$2SAr!u[9Z!#Mc5s!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McK!+0a+At!#McAA!#Mc3uO!#Mc~!#McP_!#Mc-!{c%v!#Mc~!#McwrQAs!#Mc`;4!wl$R!#McCr!#Mc+w!#Mc/Z!#Mc~!#Mc~!#Mc~!#McHtO!#Mc~!#Mc8!+9{o!#Mc~!#Mc~!#Mc~!#Mcb;5!#Mc6xO!#Mc~!#Mc467!#Mc~!#Mck!#C-$y!#Mc2y!#L}%z!#Mc=!sa%{!#Mc%|!#Lq,{!sd&}O2SA~!#D,%!sG1!#Mc0B0Q7eQA|QA~!sO3@yO2SB1!#Mc%|O!#McK}QB1!#Mcc{QA{!#Mc&{!#Mc8B0!#Mc~!#Mc~!#Mc%;4O3SB2!#McYB2!#Mc1B3!#7F+!#Mc~!#Mc6!zQ$B4!#Mc/B4!#Mc~!#Mczm!#Mc-1^O2SB5!#Mc-!#K-9m!$ti+^!+WD$1SB6!#Mc>@!#Mc6AO3SB7!#Mc;!sE$8!#Mc'B8!#Mc5B!#Mc$EQ>]!#Mc0q!#Mc-3_O2SB9!$BX1^!s>&:!u[9q!#Mc4B;!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McL!&rO'B<!#HuAM!#Mc2B=O!#Mc~!#McPv!#Mc-!{c%>!#Mc~!#McvB:QB;!#tHaRQ!&g3-!#Mc;B:!#Mc'B?!#Mc/q!#Mc~!#Mc~!#Mc~!#McGB<O!#Mc~!#Mc9K!#Mc~!#Mc~!#Mc~!#Mc~!#McRA!#Mc5B@O!#Mc~!#Mc41^!#Mc~!#Mck!#C-$A!#Mc1BA!#L}$BB!#Mc=!sa%C!#Mc$BD!#Lq+BC!sd&EO2SB!/Wa%!sG2!#Mc1GQ7eQBDQBF!sO3!#Mc$H!#Mc$BDO!#McJBEQBH!#McbBCQBC!#Mc%BC!#Mc9G!#tH~!#tH~!#tH&RO3SBI!#McZI!#Mc2!,`d+!#Mc~!#Mc7!zQ%K!#Mc0K!#Mc~!#McyB5!#Mc-!#B<$L!#K9,!#K-9B5!#Mc'3_!v+$O1SBM!#Mc>C!#Mc6DO3SB!%}X;!sE%!%}X+B!%}X6E!#Mc$HQ>\!#Mc/B9!#Mc/jO2SBP!#Mc0!&Sq$2SB!%e+8B9!#Mc5R!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McL!+\s'BS!#McAY!#Mc3TO!#Mc~!#McOB>!#Mc/!{c$U!#Mc~!#McwQQBR!$i8axQ8J!/\+EB!&+'+BV!#Mc-B9!#Mc~!#Mc~!#Mc~!#McHSO!#Mc~!#Mc9W!#Mc~!#Mc~!#Mc~!#Mc~!#McRM!#Mc6WO!#Mc~!#Mc43_!#Mc~!#Mck!#C-$X!#Mc2X!#L}%Y!#Mc=!sa%Z!#Mc%[!#Lq,Z!sd&\O2SB!1\^%!sG2!#Mc1^Q7eQB[QB]!sO3!#Mc$_!#Mc%[O!#McK\QB_!#MccZQBZ!#Mc&Z!#Mc9^!#Mc~!#Mc~!#Mc%4xO3SB`!#McZ`!#Mc2a!}c+!#Mc~!#Mc7!zQ%b!#Mc0b!#Mc~!#MczL!#Mc/jO2SBc!#Mc-!#K-9L!#Mc+!#iX$O1SBd!#Mc>F!#Mc6GO3SBe!#Mc;!sE$f!#Mc+f!#Mc5H!#Mc$KQ>[!#Mc0P!#Mc-4DO2SBg!#Mc1j!s>&h!u[9P!#Mc5i!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McL!+r|'Bj!#McAe!#Mc3kO!#Mc~!#McPU!#Mc-!{c%l!#Mc~!#McwhQBi!#Mc`3~Q8JQ4F!#McCh!#Mc+!%d_/BP!#Mc~!#Mc~!#Mc~!#McHjO!#Mc~!#Mc9c!#Mc~!#Mc~!#Mc~!#Mc~!#McRY!#Mc6nO!#Mc~!#Mc5j!#Mc~!#McljO2SBo!#Mc2o!#L}%p!#Mc>!sa$q!#Mc%r!#Lq,q!sd&sO2SBt!#D,%!sG1!#Mc1uQ7eQBrQBt!sO3!#Mc$v!#Mc%rO!#McKsQBv!#MccqQBq!#Mc&q!#Mc9u!#Mc~!#Mc~!#Mc%3~O3SBw!#McZw!#Mc2x!}c+!#Mc~!#Mc8!zQ$y!#Mc0y!#Mc~!#Mczc!#Mc-!#B<$z!#Mc-!#K-9c!#Mc'4D!'T{$1SB{!#Mc>I!#Mc6JO3SB|!#Mc;!sE$}!#Mc+}!#Mc5K!#Mc$NQ>Z!#Mc0g!#tH/kO2SB~!#Mc0!0uI&C0!u[9g!#Mc4C1!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McL!,1,'C!&ZiA<4!#Mc2C3O!#Mc~!#McPl!#tH/!{c$4!#Mc~!#McvC0QC1!#tHaFQ!&rmGC!/2o'SC5!#Mc/g!#Mc~!#Mc~!#Mc~!#McGC2O!#Mc~!#Mc9o!#Mc~!#Mc~!#Mc~!#Mc~!#McRe!#Mc5C6O!#Mc~!#Mc44D!#Mc~!#Mck4DO2SC7!#Mc1C7!#L}$C8!#Mc=!sa%9!#Mc$C:!#Lq+C9!sd&;O2SC<!#A[$!sG2!#Mc0C=Q7eQC:QC<!sO3@yO2SC>!#Mc$C:O!#McJC;QC>!#McbC9QC9!#Mc%C9!#Mc8C=!#tH~!#tH~!#tH&FO3SC?!#McYC?!#Mc1C!&kJ+!#Mc~!#Mc7!zQ%A!#Mc/CA!#Mc~!#Mczz!#tH/kO2SCB!#K9,!#K-:z!#tH+k!,Wh$1SCC!#Mc>L!#Mc6MO3SCD!#Mc;!sE$E!#Mc'CE!#Mc5N!#Mc$QQ>Y!#Mc0~!#Mc-1\O2SCF!#tH1k!s>&G!u[9~!#Mc5H!#Mc~!#Mc~!#Mc~!#Mc~!#Mc~!#McK!,9^+CI!#McA@!#Mc3JO!#Mc~!#McOC4!#Mc-!{c%K!#Mc~!#McwGQCH!#Mca1Q!,N5/!#Mc;G!#Mc+L!#Mc/~!#Mc~!#Mc~!#Mc~!#McH!,2T~!,2T8QQ!,Bxo!#Mc~!#Mc~!#Mc~!#Mcb<4!#Mc6MO!#Mc~!#Mc43k!#tH~!#tHlkO2SCN!#Mc2N!#L}%O!#Mc=!sa%P!#Mc%Q!#Lq,P!sd&RO2SCS!#D,%!sG1!#Mc1TQ7eQCQQCS!sO3!#Mc$U!#Mc%QO!#McKRQCU!#MccPQCP!#Mc&P!#Mc9T!#Mc~!#Mc~!#Mc&1O3SCV!#McZV!#Mc2!0J|+!#tH~!#tH8!zQ$X!#Mc0X!#Mc~!#McyCB!#Mc-!#B<$Y!#Mc-!#K-8CB!%8O+\!'3v$1SCZ!#Mc>O!#Mc6PO3SC[!#Mc;!sE$\!#Mc+\!#Mc5Q!#Mc$TQ>X!#Mc/CFO2Q?>!#MP'!+;r$2SC]!uH9F!#MP5^!#MP~!#MP~!#MP~!#MP~!#MP~!#MPL!,OT'C_Q?EO7SC`O!#L~~!#L~PK!#L~/M!'O{4!s+Y!#L{~!#L{1]QC^!#L{a|Q8JQ8e!#L{C!'gO'SCa!#L{-CF!#L{~!#L{~!#L{~!#L{H_O!#L{~!#L{9J!#L{~!#L{~!#L{~!#L{~!#L{R@!#L{6bO!#L{~!#L{41\!#L{~!#L{k!#BF$c!#L{2c!#L=%d!#L{=!sa%e!#L{%f!#L1,e!sd&gO2SCh!#CE%!sG1!#L{1iQ7eQCfQCh!sO3!#L{$j!#L{%fO!#L{KgQCj!#L{ceQCe!#L{&e!#L{9i!#L{~!#L{~!#L{&|O3SCk!#L{Zk!#L{2l!}c+!%7g~!%7g8!zQ$m!#L{0m!#L{~!#L{zYO2Q?M!|I&!#JF9Y!#Lh+M!,uO$1SC!&+v?R!#Lh6SO3SC!&+v<!sE$!&+v+C!&+v6T!#Lh$W!,#R%1YQ!+_M$!'rp%2!'rp,CqQ!#sF'23O2SC!%`g8:>O1SCs!-4|$!#Lr$t!'rp~!'rp:!'rQD>j!|wG!'qc'!uk%u!'qcTCv!~v$5!v}$!-N8$`f1!v{/!{>/SCwQ!'q6jCrQCt!#mJfCu!#GMC!%~s+Cx!#GM-:>Q3cQ!+a^~!+a^e!xY%:N!%G;$Cy!xQ1!#5bFNSCz!tu&!'n0':c!%Ou$4!'n08C{!'n0h!'Fd03!$OO&!#6:$!%GB$C|!'FZK!-Dz$;y!'FPh!&,DDC|f!'FP+C}!#@v+:>!#@k1:>Q;qO2SC~O2O2SD0p!'pK2:>!#@c$D1!#?q%C~O2SD!#\w%!s<+!sr%1^!#@S%D3Q7eQD1QD2!sJ4!#??,^O1SD4O2SD5!#@c$D1O!#@cK~QD5!#@cb:>!|[$p!zi$>O2Q;qQD4Q;z!'pX,D6QD3!'pX~!'pXo:N!#@KSCy!#@@+D!'@H+!'og\3kO2SD8!#?a/D8!y4-9Q!'oK6Q!'o>~!'o>'!+lW-2!'o'0!#<m9>r!#?C'23!#e,&D:!#?C>U!#?C6VO3SD;!#?C;!sE$<!#?C'D<!#?C5We!,4r1!s$7g03H@SD=!t5/!,0^$!t8$O2SD>Q=zQ1~QD>Q=|!s/'~!s/&>1!s/'5!s/'8!s/';!s/'>!s/'A!s/'D!s/'G!s/'J!s/'M!s/'P!s/'S!s/'VQ26QD>!'lA4!'lO1D?O3SD@O4SDAeQDAg03IOSDBp,2fxQ1hg03JaSDCQ2X!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%y5_O1SDDO1SDEO1SDFO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$tSDGQ1~Q!-MZ%!s/$28!s/i!swt!s/~!s/@26Q1|!-431DHO3!s$USDI!s}$?Q<jO1Q8|Q<j!2/R$DJ!s?6bO2SDK!s?6!0b?'DL!sD56Q!+u=$!s<&O1SDM!tO,NQ<lQ=rQD@p+042!se$!,IHioO!,IH7SDOQ5<!,II$Q1m!2;B$40Q1og03L;SDP!uG$qO1SDQQ1~!uX$B!#S?%~!uf'x!s4+<e!sK,3b!sK,BQ3c!s40d!s40e!s40h!s4,Z!s/'v!s/368!s/'^!s/']!s/'X!ss,5H!t%/5I!s40J!u-,g!t74BQ5M!sT0N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!x=%!yZ$3!s$aSDRQ1~g03MJSDSg03NVSDT!,E~%!2'{%KQ11Q3K!zo%UO1O4SDVQ1~QDSQDT!,G2%2!#YG%68O4SDW!sE-!2:S'eQ5`!sw$MO1O2O4SDX!sl03k!sl,0O4!si<6QO2!sE0fQ4D!sa+!-@H/!sf9U!sf43j!sfOL!sf5_!sfOG!sf41^!sfOB!sf467!sfO=!sf42]!wA,U!sa?8!u15!#_$%!tN/!6X='!2Y=$8!#:t-Y!tjA0!t/5Q!t&3pO1SDZ!sn@5m!sn2vQ4qQ!2:|-Q26QDS!|PISD[!s1,\QDDQ!,\[$!,]t'!,]c'!,]R'!,]A'!,]0'=pQ!,]912Y!uE$2Q<!2Yz$D]!u%%!sJ0!uq&!sB8^!s=83b!s=9c!s=9d!s=9e!s=9h!s=9i!s=84y!s=85C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=%!,eI0!s$WSD^!s5/!t7$yQ5s!s/'x!s/'t!s83>4!s/'7!s/':!s/'=!s/'@!s/'C!s/'F!s/'I!s/'L!s/'O!s/'R!s/'UQ26Q=y!#3M>SD_!s,%`!u4%!#`p$=yO2SDaQ!,[d$!uH%5x!vg%!s=3t!#4\%aO1SDb!u|$D_!sq&!s%%<jQ1WO2SDc!2kl$DdQ<jO2SDeQ4<Q!s4$!s/$cQ3nQ4<!sV%!2By$O4Q3cO4SDfQ6Q!tN&!s\DfO4!+nx$!#9d0!s^D]!s^+b!sYKa!sY+`!u}&e!w4'SDgO3O9SDhQ<QQ3pQ49g03ObSDiQ3t!-bK$2SD!t$%!s9+Q!sU$O4SDkO2Q1HQDjg03Q1SDlQ1hQDCQDGQ44QDIQDNg03R8SDmQ1m!#Hm%!+|O$DOO2QD@O5Q!-c\&8QDkO3dQ45g03SJSDnQ16f0O1Q1!3Rz$1!-[O$6f2O1f1f0!/4]'4@f3!3>-$@!6``$O3SDo!#k@$!sI,!-Eg$!s/$0O2!sc&6f3O1!sA$!,Nk%SDpQDo!sB&4O1!t$$!1AC+Sh!3;p%3f0n20!#i/&12!s-%0i2Y2b!#k\$Yi2Z2b!-ve$Z!s+$ISDqQ!uM4DppB112Y!s+$Z!s+$ISDrf0Q1<Q1nQ1PQ1mO1SD!+8h&1m!w=%!uM$!sK%!uO$Q1<QDsO2O3dO4i2[1HpB212[SDtf4f3!u/&L!2`X,Yg03TLSD!,q_&3!,ors40O!,orEDvg03UWSDwQDhO1SDx!xL%YQ1!+^o&!6h\$3VaSDyg03WoQ<lg03Y=O2SDzQDxO2O2!-z2$D!sZ%=Q1I!xc%SD|!-f}$45!y4'!,XY-0!v#%ZFSD~!#mc$41QDvQDhO4!2ch343!#OL%1Q1oO5SE0!sC'f0Q!-cH$!uD$[PSE1!uD%E2O2O1g03\XSE3QDv!se$g03]eSE4!sJ&5O3!sw$!#px$!#r7%2O!3+9-YQ!wo+4!wou1!woGE6Q!wb0!w1+!w$+6!w$%!v}2Q!vx+2QE6!vx:4!vx&2!2gb%!vu2E6Q!vh%QE3QE6!ss&!vV9!2h|H4!3dd%4!3dd$SE7!2i#Y4!3dg'43!2i#M48!z\$E8O3SE9!vQ/!uB%!uF+!2i,1!xz16!xzu3!xzH:!xz=E8!xq>4QE:!xq/E7!xZ5:!xZ/!{Y&!xZ4!u}07!u}u4!u}H;QDxf1!u}5!xT+9!{yB5QE;!{y:7!z_&5!{y11!vE';!vE/;!ss&!vE1!{qJ!3g0%4!3g0$SE<!{q[!3g3'4!3g3N4!,?g$E=!vF1!{n@!xi+9!xiu6!xiFQDxf3!xf51If6!uC%>Q!uF3!xf08!u5&:!u5u7!zxH?!}<0<!yu+4!yu'?!yu/?!u&%!yu4!ut47!ut%@!xH&=!{eB9!u}&;!u}u8!u}HA!}3:;!{y&9!}315!v<'A!v</A!sP%!v<0!}1J!3k5%4!3k5$SEB!}1[!3k8'4!3k8N4!3k8Of0!x]39!x]%C!st&?!s5%D!x`><!x`&>!x`u;!x`HE!{_0B!xI+8!xI'E!xI/E!u&%!xI2!uF-=!uF&?!uFu<!uFHF!{$:?!yp&=!{$19!u]'F!u]/!yY%!u]/!z~J!3n%%4!3n%$SEG!z~[!3n+'4!3n+N4D!z~R!w~+?!w~&A!w~u>!#96G!zC-G!wd+<Q!/20,4B!tju?!yjHH!y2/H!xN%!y20!xu3!5zo%4!5zo$SEI!uH+=Q1P!#u\$EJg03^nSEKQ!s%a!t7%?Sg03`6SEL!0s&$O2SEMO3Q?|Q!s9&`!uj&@O1!$Zr/3SEN!td$!,yQ54@O1O2SEO!sx&PO1QEL!#go+ZO2SEQ!t5<!1&W$SERO3!t0&EO!tJ-1SES!su0YO2SET!su<!0iu$SEU!su/!'`Q%EV!sp/3kO2SEW!uv=^!sp%X!sp/!':^%EY!sp/!un%Z!sp<!-l>$SE[!uY0!&lk$E\Q!s`?j!s`%]!s`/!&Fh%E^!s`?!0&U$SE_!s`0!%xe$E`!tB@k!s`%a!s`/!%Rb%Eb!s`?!/U1$SEcO3SEd!tE-!$F[$Ee!vS/2]O2SEf!ss=M!ss%g!vS0!$_j$Eh!sp/67O2SEiO3QCs!sp$cQDUO2SEj!}5+SEk!$Nb+!#3H$!|~2!#3H'C!#3Ht@!#3HGlQDQ!#3H'l!}h%D\!#3H=!5+1%4!5+1$SEm!uH+>QEJ!#3+U!s%2!t&%?SQ!#3'9A!#3'4n!#3';A!#3'$o!|;&pO1Q!~s:A!~s-q!xk,o!~s1rQ!~c:A!~c-s!se/!~c'tQ!~S:A!~S-u!s`/!~S'v!{c;A!~C-w!u%0!~C&x!s`@!~C&y!s`/!~C'z!s`?!~C'{!s`0!~C&|!tB@!~C&}!s`/!~C'~!s`?!~C&F0!tB0!~@%F1Q!~0:A!~0,F2!v@0!~0%F3Q!}x+!}m,!#@2$ef0O1QEk!3DW%E!#fT$!{t3E!{t&C!{t%F4!{t+?!{tlC!{t>B!{t4F5!,BX&!{P:B!{P,F6!v3+!|J5B!|J$F7!{h0F8!{h;B!{h,F9!s}+F!'tx'F:!{h;B!{h,F;!s`/!{h&F<!y0;B!{h,F=!s`/!{h&F>!s`@!{h%F?!s`/!{h&F@!s`?!{h&FA!s`0!{h%FB!tB@!{h%FC!s`/!{h&FD!s`?!{h'E!tB0!{h&F!{h;B!{h-G!v@0!{h&H!{h9!3an%EoQ:VQE!6X2%!#:a$!#8?nnQ1P!t,$!zk,qO3Q!#6f-sO3Q!#6<-uO3Q!#5j-wO3Q!#5@-yO3Q!#4n-{O3Q!#4D-}O3Q!#3r,F0O3Q!#3H,F2O3Q!~v9QDqQ!#rQ'rQEJ!#rI&q!#rI2r!#rI'EJ!#rI%!#rD%FI!#TB&!7[/$q!7ca&<!sm$dO3QEJO3SFJQ1dQ1=QEJ!sT$!#3~2!6?f%4!6?f$SFK!w[+Af0!wNU!s%3!t%%!#3}%SFL!yp6D!#4$-SFMO!#6_+!#3O1D!sH%N!xT&SFO!su:2]O2SFP!sp-FN!t2/QO1!y-$SFR!sh:67O2SFS!sh1!s}%TO1!y[$SFU!uD;^O2SFV!sc1!sx%WO1!yH$SFX!sc:3_O2SFY!u22!sx$Z!sc+[!sc;jO2SF\!sc1!sx%]!sc+^!sc:4DO2SF_!sc2!sx$`!sc+a!tH;kO2SFb!sc1!sx%c!sc+d!vO;\O2SFe!tH2!sx$fO!|a%SFg!sc;MO2SFh!vO2!sx$iO1!}6$SFj!}9'SFk!#4J-Rf1Q1rf0!#4D'!|%-F!|%&D!|%&l!|%+@!}m$K!s%b!t&%!|&+m!uV6C!|&1n!|&=C!sH%!#5X&SFp!su:!{'%q!vM/!#Er,SFr!|&+s!sh:!{0%t!sh1!s}%u!|&+v!uD;!{0$w!sc1!sx%x!y>+y!sc:!{0%z!u22!sx${!sc+|!sc;!{0$}!sc1!sx%~!sc'G0!sc:!{0$G1!sc2jO2SG2!sc+3!tH;kO2SG4!sc1!sx%5!sc+6!vO;\O2SG7O2O3SG8!tK-!s{$9O1SG:!#=K:C!|,'G;O2SG<!vU0!s~$=O1SG>!#:C6g03a3SG?!#aJFI!|8&G!#bX%!#aGXH!#aG'F!#aGNK!#aGLfAQG?!u>>!5Sz%4!5Sz$SG@!~P+BQ!7rf+GA!uUX!5T9'4EO1O<SG!tR%!7rt9BO5SGC!sH$!#kA&B!/nr$GD!/n>$GE!sD3wO2SGFQ1yO3SGG!vL01IfDf1O2SGH!vU&J!s5%I!vXAQFkQ<S!vH&!#>[-Q1rQ!#6I'!v+VF!sd$!v,$D!v,%J!v,?AO5SGK!ug0A!v,&L!v,&M!sD3!v,$N!v,&O!v,3C!uv%P!v,&I!s5%Q!v,1SGRO2SGSO2SGTO2SGUO2f0Q<SQGJQGUg03aMSGV!4D-W!u|&jg03beSGWQ!s%=g03dDSGX!vL$g03ecSG!5?e%4DO1g03gDSGZO2SG[O2SG\!#c=$G]!#bN$G^!#34%_!#We$G`!s-&a!s-&b!s-&c!s-&dg03hbSG!we+2SGfg03j=SGgO2g03k[SGhQ:>g03m<SGi!uC&gQGfQFhQ4bQFiQ67QGgQ!sC+dQGdQFe!sC$fQ2]Q!t-+!sJ,aQGcQFb!sJ$cQ!1WG$!sC+^QGbQF_!sC$`!sC3[QGaQF\!sC$]!sC3XQG`QFY!sC$Z!sC3UQG_QFV!sC$W!sC3RQG^QFS!sC$T!0R\%!sC+OQG]QFP!sC$QQDYQDY!sC,LQG\QFM!sC$NQDZQDZg03n\SGj!yF]p+04E!vT$QGZQ4rp+04C!-?/5DO1!w}%kO1SG!%=c$QQ2mQGk!s>%m!%1,\!%:}=!%0#?>yQ7YQ!-nj'!%/m@Q1!0\H&?rQ?r!}M$12<!-O@,!2{qBSG!-,V$!%:5B!uT/;!-P7$!0R}%Q1!%GU&GZ!%8/$G!+qh&eSGoOBQ@F!#Ny&`Q1_QG\O1SGp!#B,,GqO2!sI,!#C:'GpO2O2!-iN&!#FI+!-5B&3Cf0Q1c!#7-'5SGrQGlQ!w}_1!%6+V!%?t@!,k_$PQ!%5L$8RO3SGs!%X`&G!%_PC!37cj!tB+O7!%YwJSGu!v2&!%6^&!#A^$vQ1af!#\4'GwQ9IQ1YQ:R!-#>$9JO!%hM4!%6j'SGxf0!,iL3OO1!}q+GO4SGy!zvA!zsHGpg0403SGz!~k&[O2SG{O6!z'&4QQDZ!0[P%!#8J$|!uH%}O>Q@F!z8&Gq!|u,!#Dc'E!#JC&G~!v8&!{4+H!0fa+!zy7!sn$!s\$QH!s]01!s]+!{&b!#4%Z!%M9'8]O3Q7Y!s7&!s=+4wO3SH!+66$SH3!#4PGSH4!v\/f0!vT$Q!uc%1!sG$5f0!xs,O1SH6!xihQ!xW$1_QG]O1SH7g041\SH8Q!#>7&H9O6!xQ:!#PG3E!wi%!1aQ-H;!sN/f0O2SH<!xhE!s]1QH!s^$=!xik!#4m@!%CE@f!xa,7X!s/&9T!x\&>O!x^I!#3?%H!4eJ&!vr-f0f!vV$@!vc,!|I&`f!#To-HA!#Kp%!#39+HB!y:/!v\+O2SHC!yCnH7Q!y'1Gr!#9t9!#;7$H0!#;7$H!#9}1HD!#9}~!#9};!#9Bf!%{UEH2!%IXGH2!#9lZHE!uy&!#9P'!w5%1`f!%l;,SHF!wD&F!#9hBHGQ!#9Fi!y>1!#9<+YQ!#91%HH!#91-1`QH!0f6-HI!{z1!#9A'67O2SHJQ!#923!#4H-HJQ!#8s,!#3h<J!tF$!|a0K!#9R~!#9RO;4!#9R-H!,l7%HL!#9DIM!v_/f0!vW$Q!uU%!#9D$NQ!#96o!~q+_QG^O1SHOQH8Q!#PB&HP!#34'!xI2H:!#>]$HQQ!#8d3!xB0QQ!#8L,!xB=Q!#9+0!xC$R!#9+~!#9+Jr!#9+5H>!xD&S!#9+Q!t\'!ve,@!#>n$!#8v%QH!&b?,SHU!#8w4VQ!#8`wHOQ!xZ1!#8h'GqQHD!#8t@!%W3$!}H$!#8t/W!#8t~!#8t~!#8tG3!#8tH3!#8t[X!uy&!#8t3QH!-->-HY!wE&Y!#8uCZ!#8ux!yS'!#8}'3k!#8}'[!#8}2!$@f,SH!12Y-!#8}-1^O2SH]!#8}4!#44-H]!#8}4!#4%/]Q!#8f,!#4%<]!tf$!+0O,SH^!#Kq~!#KqPR!#9E/L!#4#%_!#9EI`!w#/f0!vw$Q!uU%!#9E$a!#9Ex!#3V'_QG_O1SHbQH8Q!#ba&Hc!#3q+!xq1H:!#>i%d!#9M4!xj0d!#9M4!xj0dQ!#95,!xj=d!#9m0KO2SHe!#9m~!#9mI;5!#9m6S!xl&f!#9mQ!2_\&!#9m-67!#9m-U!{d/h!#9m4i!#9m~6QHbQ!y&1!#9u'HI!#9u+GqQHW!#:%@K!#5b%K!#:%1j!#:%~!#:%~!#:%GL!#:%HL!#:%[k!uy&!#:%5Y!yP/l!wE&l!#:%Cm!#:%~!yg,!#:1'1Q!#:1'n!#:12!'s5,SHo!|70!#:1+3_O2SHp!#:15!#4p,Hp!#:14!#4e/p!#:14!#4e/pQ!#9r,!#4e<p!u-$!1c3-Hq!#:Q~!#:QO4x!#:Q/_!#4c%r!#:QIs!u^,!%uI$_O2Q!uU%!#:Q$t!#:Q~!#4:,_QG`O1SHuQH8Q!#v4&Hv!#4U+!yA1H!-SG%Hw!#:Y5!y:/w!#:Y4!y:0w!#:Y4!y:0wQ!#:A,!y:=w!#:y0!ti$x!#:y~!#:yJA!#:y6!,sJ$SHy!#:yQz!t\&!#:y-1^!#:y-!1\b-H{!#:y4|!#:y~!#:y+HuQ!yR1!#;%+\!#;%+HI!#;%+GqQHj!#;5@^!#6n%^!#;51}!#;5~!#;5~!#;5G_!#;5H_!#;5[!$]M$!#;57!,I8,SI!#dM%I0!#;5BI1!#;5~!#;5+!y{'!#;&4!2iI-I2!|@0!#;&,jO2SI3!#;&5!#5A,I3!#;&5\!sF1K!#56=I3!#;&4!#56-I3Q!#:k,!#56;I3!uN$!'j%,SI4!#;J~!#;JO3~!#;J/!,[M$SI5!#;JHI6!u^,!#;J$jO2Q!uU%1!sG$7!#;J~!#;J+!#4c'_QGaO1SI8QH8Q!$2X&I!#mb+!yi2H:!#Af$I:!#;R5!yb/:!#;R5\!sF1R!yb?:!#;R4!yb0:Q!#;:,!yb=:!#;r0qO2SI;!#;r~!#;rJM!#;r6y!yd&<!#;rPI=!t\&!#;r-3_!#;r-!2~P-I>!#;r3I?!#;r~!#;r4I8Q!yz1!#;z+o!#;z,\!#;z+HI!#;z+GqQH}!xc8!#<-'q!#<-%q!#<-0I@!#<-~!#<-~!#<-Gr!#<-Hr!#<-ZI!1K{&!#<-4I!$+@-IB!#<-%B!#<-CC!#<-~!#<-4!z7'!#<63I!2e$-ID!|\0!#<6+4DO2SIE!#<64!#5}-IE!#<65o!sF1K!#5r>E!#<64!#5r/E!#<64!#5r/EQ!#;w,!#5r<E!un$!,<[,SIF!#<V~!#<VO4F!#<V-I!,J@$SIG!#<VIH!u^,!/8-$DO2Q!uU%!#<V$I!#<V~!#<V4!#5G'_QGbO1SIJQH8Q!$H0&IK!#5b+!z91H:!#CB%L!#<^4!z20L!#<^5o!sF1R!z2?L!#<^4!z20L!#<^4!z20LQ!#<F,!z2=L!#<~/I4O2SIM!#<~~!#<~JY!#<~5I<!z4&N!#<~QO!t\&!#<~/j!#<~,I!-d/-IP!#<~4Q!#<~~!#<~<IJQ!zJ1!#=-'I2!#=-,o!#=-,\!#=-+HI!#=-+GqQI@!xw8!#9'&I4!#8s%4!#=:1R!#=:~!#=:~!#=:F!#JH+!sS@I5!#=:[S!uy&!#=:5B!z4/T!wE&T!#=:CU!#=:~!#=:<!zK'!#=B4!-iF-IVQ1!#=B73kO2SIW!#=B5!#6a,IW!#=B4!#6V/W!#=B5o!sF1^!#6V>W!#=B4!#6V/W!#=B4!#6V/WQ!#=',!#6V<!v6%!#~|-IXO!#=b~!#=bE:N!#=W,G!#6I%Y!#=WI!5&u+QD8Q!uC%!#=P$[!#=P~!#=P<!#5q'_QGcO1SI\QH8Q!$^Z&I]!#64+!zO1H:!#Dd%^!#=X5!zH/^!#=X4!zH0^!#=X5o!sF1e!zH?^!#=X4!zH0^!#=X4!zH0^Q!#=@,!zH=^!#=x0FO2SI_O!#=x~!#=xIe!#=x6N!zU&`!#=xQ!5%h&!xU,@!#E:$!#=x'!2g`-Ib!#=x4c!#=x~!#=xDI\Q!zr1!#>$+D!#>$+I2!#>$,o!#>$,\!#>$+HI!#>$+GqQIR!y38!#>4'!$F:%IF!#>41d!#>4~!#>4~!#>4GG!#>4HG!#>4[e!uy&!#>45T!zH/!0sG%If!#>4Cg!#>4~!#>4D!z_'!#><4!2`n-I!1&}$!}<'!#><+1\O2SIi!#><5!#7E,Ii!#><5D!sF1K!#7:>i!#><5o!sF1q!#7:>i!#><4!#7:/i!#><4!#7:/iQ!#=},!},7!sM'1`QI!'YL,SIj!#79j!#U@d|!#U@/!+\S$SIk!#>gIl!u^,!#6z$\O2Q!uU%!#>n$m!#>n~!#>nD!#6g'_QGdO1SInQH8Q!$vJ&Io!#7&+!{11H:!#F@%p!#>v5!{&/p!#>v5D!sF1R!{&?p!#>v5o!sF1x!{&?p!#>v4!{&0p!#>v4!{&0pQ!#>^,!{&=p!#?>0XO2SI!$/Ak!#?>]<4!#?>6!,%@$SIr!#?>Q!3dm&!xu,@!xu$!#?>+!$4B-It!#?>4u!#?>~!#?>LInQ!{B1!#?F+V!#?F,D!#?F+I2!#?F,o!#?F,\!#?F+HI!#?F+GqQId!yG8!#?R'X!#;3%X!#?R1v!#?R~!#?R~!#?RGY!#?RHY!#?R[!4u5&!#?R5!3z0-Ix!wE&x!#?RCy!#?R~!#?RL!zs1!2\n-4QQ1|Q1Wg043E!#9\&2]!s;,bg044?g044\!61\$!$pH$Q9_!$rX%O2Q1^!21+3!s41QG|O2Q4QQ2]!s1$SIz!#58'!$@?$IzO2!5x[$4DO1fLO6!to,!%/V,|O2QIzO3e!#Ar2!/%H,SI{Q!#3p-!#Ar,MO2SI|!#Ar5!#:A,I|!#Ar5V!sF1K!#:6>|!#Ar4!#:6/|!#Ar5!#:6-|!#Ar5\!sF1F!#:6>|!#Ar4!#:6/|Q!#A[,!#3m6!sM'1`QI!/ij-I}!#:5j!#B:[!$u$,I!'R?/!#B+B~!uP,GvQ!u@%112<SJ0!#A}~!#A}L!}Y+_QGfO1SJ1QH8QGdQ!%9D-J2!#9p+!{K1H:!#J8$J3!#B45!{D-J3!#B45V!sF1R!{D>J3!#B44!{D/J3!#B45o!sF0!#B44\!sF1M!{D>J3!#B44!{D/J3QI!$6JEJ3!#BT0jO2SJ!$6Kk!#BT^@!#BT6!$6L$!#BQPJ!2^;&!y:,@!#8,$!#BQ't!~;,!#BN3J6!#BN~!#BNTJ1Q!{d1!#BV+h!#BV,V!#BV,D!#BV+I2!#BV,o!#BV,\!#BV+HI!#BV+GqQIv!yU8!#Bb'j!#>C%j!#Bb0J7!#Bb~!#Bb~!#BbGk!#BbHk!#BbZJ!5g7&!#Bb5x!#:&,J9!wE%J9!#BbBJ:!#Bb~!#BbT!{/'!$ZG'67!$ZG&J;O>!#o;~!#o;D!1?M'!wsAQ!#3]'D8QD8!#3A&!0P4$!%E7CJ<!w7GOAQGJeQ<SQGKQGTg046;SJ=!%RF7p+04GfAQ27p+04Bf9Q45O:!sb$MQGSg047PSJ>Q1=QGLQ!&'~-G!&'~tD!&'~FJ?g047nSJ@QDR!%T@$JAO2O1Q1Vf=Q1uO1SJB!y;$=Q1VO2SJCO6QGMQ1d!s9%!s+$HQ1=f0Q1V!#:Y%RQJCQGDf0O6SJDi2\1!w+%\!v&$OQGRQ!u}&N!u}&J?Q!tR&wO2SJE!tR%PQ1xO1SJFf=Q1wO1SJG!tZ&JFO2SJH!#Hn%!so$JFO3SJI!th&JF!th0y!th+!%qt,JFQ1y!%IV&x!%qt1JF!%qt'1yO!%qt-QGF!uP%J!uK&1{Q29f;f1g0498f1Q27Q27Q45f0O5O2i2]2Hr!tM$]!s+$0SJK!'QV0i2^3Hms!sv$^!t4%!s2%i2_4__rc!s4$_!sd$^i2`4Hinv!s4$!0iA%n211100001012!#Lb%!sF$[i2a3Hf!tM%a!sSEb2H!:Kp$b!sRC!s+$!7#1%n20!sL-124000i2c1e!u-$ci2d4Hsok!s4$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!v#%gi2h4Hsc!~#%hi2i4Hsc!'`U$ii2j4C19!~t%ji2k2L9!t`$kf0O1Q2RQ56O1!2Xc&!2Vq&i!1cS%k!1Zgth!s6,[!s62]!s6'!}F6!}J6LO3SJMQ!6Dq+!2U,'!2U?'!2UQ'!2Uc'q!1RP+1!6_<,!6]~,JNO3SJOQ5tO2SJ!694'qQJOQ5xO2SJQQ!2V|2!6AZ3!2WZ'!6@e4!2X8'!2XJ+!2X\'!6?23!2Y:'!6>=4!2Yp'!6=H4!2ZN'!6<S4!2[+'!6;^ABQDDO1SJRO4SJS!sH'dQ44Q6SQJR!6;Y$JT!sb1n!sb'EO1SJUO4SJVQ6eO3SJWO3SJXO3SJYO3SJZO3SJ[O3SJ\O3SJ]O3SJ^O3SJ_O3SJ`O3SJaO3SJbO3SJcO3SJdO3SJ!sq$fO3SJgO3SJhO3SJiO3SJjO3SJkO3SJlO3SJmO3SJnO3SJoO3SJpO3SJqO3SJrO3SJsO3SJtO3SJuO3SJv!37i+iQ!69:-!zZ$!s0'!5X@'!sB-!#H}'!s9$i!5XB-!1W{5!8]R%SJwO1SJ!+4x&2mQJw!s>%y!#?/Y!5Xn&!#:p$3O!5Xoa!s+$!60F,hO1!4<s+!s8-!6/{5h!u?%zQ!2Ni'!sc'SJ{!&Uy$!sC4cO2SJ|O2Q7eQJzQJ{!s+$|Q7f!s/$z!38b%J!%uh$!38b@!w}5!#:V&!tm,!4=T0JxQ!w>]!4>8+!+&7<!5~|7FO2SJ}!0Q15!sL/3hO2SJ~Q:?O3SK0!#5[%!6$y6!sh,!s_$4yO2Q:@!sU+SK1!sX&!s/+!0RV7!1@O':?!t;/!#E{%!#7,'!#F'&!04#4@~!03[/K2!s5/!04Y+Af2!sc1B!sN06QA0!#>-$!#M^B!5,aV:IQ!3Ap-O6SK3!#NLC!5~$DU!sHD!5{CC!+CbD!5zAC!+>IE!#P]9:HQ!5w^G!5v@C!5uRD!#R:-!trPA8!xID!+oy-SK4O7SK!08f,!5u<7O8!+5v~!+5v&HQ!544$\!544,SK!4y@&@a!2&9$ZQ1`f6!4sC$K7!0S/$!sI&9Nf6O2SK8!sL+=_O2f!7p7$!5to'9O2SK9!s3&8O!+X;'Qf;O2SK:!sc&;!5ty/K;Q1Yf=!sB+8tO!5to-!s\/!5to0!0S`$!/9R$O2!+QM$fBQ1Zf!+@b$!tN/<O2SK<Q3Cf<!+QWh!#V?7!s+$!+99Af!8oO&!#o$$5O1O2SK=!5uHG!sX'!#<Z%5O1f=f@fAfXf_f`p+01Y!0T9'mp+03lp!5^D&oOD!#=+]!5^DYj!&/2%!2ou'l!#IIti!#II1i!#II1i!#IIJK>!1j=$K?!5uK-!3Gl8K>!5u7'!}1$!3Gl0iQJL!5u1/JMQ5cQJu!#Cq/!5u19:!#Co%!s@+90!#>e%!5s@'!5s/794Q96Q97!#?:m!#3P6!5<Y382!#=@3SK@!#==7A1f6Q8B!#<{2!#=I,AO4SKB!#<gB!#;yE!#:#C!5ogD!+QJD!2EmO!#;WSK4!#;W-j!#9%s!xN8K6Q1Y!+X7%K7!#7I'CQ!%wH$!#70$2Q9QO2SKD!2O$$KE!#6h$AA!sF&7!0d?/KFQ1ZQA@Q8rO2SKG!sN$Yf<Q1Zf!&QR$SKHO2SKI!sk&3Cf7!#7KV!#7,If0QK!6^H+!#6a2!#6W&!#6k,!}Q+=!#6`A!#6N$!#6`~!#6`;K?!5m~DK>!5m~>!#4c$c!#4c0gQJt!#3W_9WQ!5jb,3O!5jb0kO3SKJ!vT^!#P<&!5jb$JL!'nF$KK!s4'fO2SKL!u^6g!u^1oQJsQ1!3B><!5Rl,!vY$!3A\9!#:?+!#QF,KM!#nJ,KN!3Ai+KNQ28O3Q9j!{%%!|L$!sP%QKMO2Q9i!s?&9kQ!sl/!wX_!#DR$!~[7!#8$0J~Q81!#8$5O!#N?=8=f3Q8C!5ea=KP!#Mkv!0WT%7O2SKQ!#Mv3R!#7KC!+in~!+in'!2N\[9BQ:HO7SKS!tSDU!#LIyKQ!#LI1TO7SK!t<,9u!#LAm!#L;&B!2OF=!#LA&2!#LA2VQ:5Q8oQ!6A=-8O2SKW!#Kc$XQ1YQKW!#KV$!#:Q$Yf>Q1Zf9!#:%%ZO2SK[!}B/1`f8!sd%\!#JUW!#:6B!#J7%!s+$V!#J=1!#3<%]!0XO7!sH'!#6\5f;fVf]f^p+01Wp+01kp!5J|&mO@SK^!#6sd!3GMAK!&`]'!3GM4K_O!3GM/9hQ:1Q:2Q:3!#9d_:4Q!5du0VO2SK`!ubgSKa!3IA4!u>0!3IA-JL!5dS'JL!+%:,Kb!3IQ1!#:+$o!#:+0pQJr!u~a;Q:<Q!uog!uL,KKQ!u4:pO4eSKc!u7,JPQJ!4`%$WQKMQ1!5UP+!zv$JNO2SKd!5bA-f!+~y$!5b5/!#;'w!#;-6!#b`%}!5ac/!sM;=\Q80!#b|7!#;_7K2!5b278Bf3Q8<!#bDz8!#;L4e!#:>C!5aE]!#:>$f!sg[hQ!0mQF!5`:D!5_e-!tPQ!0o;8:O6SKg!w1D!#;a0h!u@/!5a;dJNO2O3SKiQ8JQ!5a,+!5`?0O!#a{n!#<fA!#<i&3!#<i2j!#b+&Lf!#`/%K!'CO$!#P'%!#aG03O2f:!sM%A@Q@dO2QAAQK[!16z+7!ur$QK\!#3,'K!5\t'f!&{U%!#P1y!#=#1!#<m3!#_z3!#<s8p,1Sf;f?!#<s0j!#<x-!#7He1`QKMQ1QO2Q:VQKM!5`q3JL!#]o%k!#6y%l!sZ$L!sZ$!v{,L!v{'QK!6~_%KmO2!#MR4JP!#:L/JQQJp!#:L_!yl%!$?nT!5_ua!|a&!5_\'!5^qS!5^U0!vy%nQ:bO2Q!5^/H>O!5^/l!xC%!x\&vO2SKo!5^/0Ko!2Ce$!xC:Q!#?i0|QJo!#?i`gQ:hQ!#U3j!#U$+{!u47!5[a-JMQ5~QJ!4h5?!5Pn,!x@$!#T}9!#Th0!&[z-Kq!#Tu,q!#Tu$:n!x`%!#JY-KpO2Q:m!s?&9kQ!sl/!#@pw!#TO,!#SsD!#Rz~!#Rzp!#R[f!#Qg,!5Zy0!#Qg~!#Qg'!#QQ-KXQ!#Q3$!#Pw2QK!$}/-Kr!#P~~!#P~$Q!#Oq~!#Oq&q!#Oq=s!#Oq0!#M}7s!#M}=}O2!#K_:~!#Mm3mQ!#Kn-62QJl!#5<`sQ:t!#5<t!5Y43!uF$!5Y4-JMQ64QJ!4eo?:}!#5<J2]O2SK!$ZA,SKu!#57,u!#57%z!#575tO2Q:y!#57,t!#57~!#57~!#57~!#57~!#578{!#57~!#57`!z+%v!#52~!#52~!#521u!#52=w!#52Ew!#52<63!#52;!5Y,-!#52%j!#5205QJi!$#V/!5Y,,8Q!5RbB!#s^-f!#s^E!5RbA!u&%5!#4n06QJh!5Rb+Kb!ua$!s[46!s[1:QJg!#7Y_;6Q;7!#7Yu9!#7Y7:!u41<QJf!#7Y>!5ER,!#7YA67O2SK!$c,-Ky!#7Y,y!#7Y$;=!#7Y5xO2Q;<!#7Y,x!#7Y~!#7Y~!#7Y~!#7Y~!#7Y7!5OS0!#7Y~!#7YT!z+%z!#7Y~!#7Y~!#7Y1y!#7Y={!#7YE{!#7Y=;!#7Y<<!#7Y3e!#7Y0?QJd!#52`BQ;C!#52u>!#527?!#520AQJ!4Un?!5C&,!#52A1^O2SK|!#52-}!#52,}!#52%I!#525|O2Q;H!#52,|!#52~!#52~!#52~!#52~!#528J!#52~!#52`!z+%~!#52~!#52~!#521}!#52<L0!#52D!sJ0!#522@!#52<A!#523b!#520DQJa!#52`NQ;O!#52uC!#527D!#520FQJ!4SF?!5@Z,!#52A3_O2SL!&{e-L2!#52+L!+WX$Q;U!#524L1O2Q;T!#52+!sl/!#52~!#52~!#52~!#52~!#52-V!#52~!#52`!z+%3!#52~!#52~!#520L2!#52=4!#52E4!#52=E!#52<F!#523_!#520IQJ^!#52`ZQ;[!#52uH!#527I!#520KQJ]!#52?d!#52KjO2SL5!#52-6!#52,6!#52%a!#5255O2Q;`!#52,5!#52~!#52~!#52~!#52~!#528b!#52~!#52a!z+$7!#52~!#52~!#5216!#52=8!#52E8!#52=J!#52<K!#523\!#520NQJ[!#52`fQ;g!#52uM!#527N!#520PQJZ!#52?p!#52J4DO2SL!5#X-L!5#X,L!5#X$Q;m!#5259O2Q;l!#52,9!#52~!#52~!#52~!#52~!#528n!#52~!#52`!z+%;!#52~!#52~!#521!5$3=L<!#52E<!#52=O!#52<P!#523Y!#52/JSQJX!#p1/!8sL,hO1!s0,f7!$KT%!8`Q/!tV%!$s<'!%5T,!#6-^!%4}'[!%4}r!u2+!5F['!s8-!%4}0!s?'O2SL=Q3C!sc2SL!-VH%!sC4wO2SL?!%4}$L=QL>!s+$?Q7f!s/$=!%4}%L=!%4}E!wN5!%4}&!tm,!5F~%!5DG%!w>G;|Q;}Q;~Q<0!$?8>!%QR=!#5[:!$Kd;!$b[@X!$Iw0L@!3AED!'jRH!5DC,SLA!#55B!vw$!2eg%!%pk%SLB!xU%9I!,z-$!5DU$SLC!#3s-!zj+5!$k[$oO!3B%^!$o-e!5EYBK>QJR!#zI@JS!#3B/JTQJWf0!#4'2JR!$ZA'!5FR%!#433JT!so1VQ6e!#3y/!9#9,!{Q$!s0'f!%uX'!sB,!#3y'!%$#&!#3yr]!#3yr]p!#3y2!s8-!#3y0!s?'O2SL!8TY$!sc0SL!$xt%!sC4wO2SLF!#3y%DQLE!s+$FQ7f!s/$D!#3y&D!#3yE!wN5!#3y&!tm,!#3y~!#3y~!#3y2!-4~'SLG!#3y,!#30T^O2SLHO2Q!~v5]!~v-n!~v~!~vHn!~vFU!~vBV!#J~0WQ6!#wX`<5Q<6!#M4uV!#M47W!u41!5NHB!5Cd,!v/$!#[@=kO2SLI!#M4-J!#M4,J!#M4$<<!#M45IO2Q<;!#M4,I!#M4~!#M4~!#M4~!#M4~!#M47<=!#[@~!#[@a!z+$K!#M4~!#M4~!#M41J!#M4=L!#M4EL!#M4=Y!#M4<Z!#M426!#wX1\Q6!#wX`<AQ<B!#52u[!#527\!#520!5KxB!5A<,!#52A!#G0$!$Zi-L!%0S,L!%0S%<H!#525MO2Q<G!#52,M!#52~!#52~!#52~!#52~!#528I!#52~!#52`!z+%O!#52~!#52~!#521!%'J=LP!#52EP!#52=^!#52<_!#522!5Kq&KcQ!5Kl$JM!5KlpO6!5F,+!tR$!%m0%aQJvO3O4SLQeQLQQ!5Kd1jQK>O!5Kd`JV!s/'!%nM&!%np+!s\+!5Km~!5Km~!5Km/!%t%'JPQ!5K-fO3SLR!5K00jQK>QLRO4SLSeQLSQ<!5K'0m!5K'$L!5K'>m!5K'$L!5K'%LV!sG6YO2SL!5K'%LX!sG6[O2SL!5K'3L!5K'3m!&&n$L!5K'-L!5K'3mQ<]O2SL]!t@&^!4Kb$L_O2SL`O2SLaO2SLbO2fHQ<SQLVQLbfD!s1$XQL!5Jj%LZQL`f?!s1$\QL_p+03g!s4$^!5Ju%f!5Ju;L!5Ju0!8P#y!%Y~-!s6-]!s6'!%Y~GLc!5KA5L!5KA&LcQ!5K94LW!sD,!5K9%Ld!sG0Y!se-!5K13L[!se-!5K18L]Q!sx$!4`P1LeeQLeeQ<iQLc!xX&lO3SLfeQLfQ<SQ!5Ev$!5EU$!5E:$!5Dv$!5DZ7!+UO$Lg!%tR+kO1Q<~O2SLhO2SLi!s[1[!s[-j!#g0+kO!5E7$nO1SLkO2SLlO2SLm!sc1]!sc-n!#Zr+kO1Q!s[%oO2SLp!zi&qO2SLrO2SLsO2SLtO2SL!{`$v!5Ev@k!%ym%LwO1SL!%ym,L!%ym$L!#F\Z!4|_'!5CN'n!$|}gLxQ!tb]CQ!5@%1!tbh!5@%'LvQ!5@%'!tv`IQ!5<O22!v[~!v[JLQ=Mf0Q!59:,2!v\nxQLuQ!59:'!tw`!59:7T!v_~!v_JOQ!5635T!vbnzQLtQ!563'!vbh!4Pw0Z!vc~!vcJTQ!53;6Z!vdn|QLsQ!53;'!vdh!53;0^!vd~!vdH!#NB81WQ!%m/,!%lU~!%lU+!%j}<9?O7SLz!#R7C!%lt~!%lt'!%~e,!54,-O!%~[~!%~[&K6QKCQ1Yf8QKEO2SL{QKFQ!%kn'=QKHO2!%k[$!54PG!#RpN!%{`>!5]V$L|!3PbC6!$$1&!8Zm/f>p!8Zo:p+040O?!|2e!~/%LiQLr!s/$gQLhp+03c!|Ke!wu:!%QL0=Z!s+$[Q85O3!%f-6!%QJ2?!&4u7C!8h_0!%QJD!}PF!#up9aQ!548F!%PY\c!%PYG!&2DE!t-9Kg!%w=0=^!#]\vi2l4__p!9#f$l!x~?K6!5?7$3Cf3!54Z-x!%N'&9x!%M|&9PQ:T!s;$f=Q1Zf6!&/J&3Cf6!54ZB!#]|[!s+$lf0QL|!54uD!}z+!~6+f>fJ!}}+!}x+!}spmQLq!s/$jQLl!#<|g1Z!uA/\O2!s5,!u3%!#=4~!#=4HQ!$$}n=9Q!$5K/!$51E!%X&$Lk!3J9+L}!|NH!&$E'Yf1QL!'oI$f!#Qg&~!zb4N!z8%!wFu!yS&p!/F+%LnQLo!ySl]!yS+^O2!s5,p+03o!yS~!yS~!ySA!$-}/!xvWHO2Q!xl:!#X;,!#?8$!vnvO4!/3d5!#Yc/!5AW'!6'Vy!#__-k!#__1k!#__JM0!5A{$M1!&oV$M1!5@/9M0!5A{$M!#95$QM2!sO>\O2SM3!sO&3!,_/%!sO7]O2SM!'h^%M4!sx>^O2SM!9:a%M5!sO>_O2SM!3Pr$QM6!5A{&!sO5DDO2SM7!sO&7!#4F$!sO8EO2SM8!sO&8!sO'!#aK0O2O2SM9eQM9eQ=iQM0Q1~Q!-cbdDDQLkO4SM:!s@4E!s@&;!-[d5SM<O2SM=eQM=Q=tQ!5A{&!5Hzz!zI/l!zI2l!zIJ!5BG$M>eQM>Q<S!57e+n!&pY%!5D/y!u2/m!u22m!|UL?Q!59W'JO!5Ae$M@O4SMAQ!5:%-nQM?Q=|O4SMB!s?6~O4SMC!s?5>1O4SMD!s?65O4SME!s?6!tP$F!s?6;O4SMG!s?6!u>$H!s?6AO4SMI!s?6DO4SMJ!s?6GO4SMK!s?6JO4SML!s?6MO4SMM!s?6PO4SMN!s?6SO4SMO!s?6VO4SMP!#i9$MQO2SMRO2SMSO2SMTO2SMUO2SMVO2SMWO2SMXO2SMYO2SMZO2SM[O2SM\O2SM]O2SM^!#ia$!/]-$KdQ4!5=U8!<>W%SM_O1SM`!#ii+M_!s>%a!#>bY>kQ!5;C10O3SMb!#:`dSMcQM`Q!thE!t\-!tt-!#>S[!/XcJ!%kr$!/XUQ!td&!/XR$Kn!/XJ9!#ku-!vn%d!vneO!50G3M!8S-%Me!$;E$MfO2SMg!sJ$`QMe!%uC$!,EP%Q>tQM?QJOO!4tJ4M@O3!/Lz+!{M$!/Lz'M@O3SMh!/Lz$M?QMh!/Lz4MAeQ<SQMBQM^!{4$wQ>x!xkI!zU;{Q!58C6\!#B9fSMi!zW_Q?2Q!55w6\O3SMj!tme!xV9vO2SMk!4aa$M!0{D+Mk!55w/Mm!xV'!55w-!55i-!xK$!55[&!s1%!x=5!2Ii$MCQM]!$Vp&!&Dw3m!#3~$n!sD$YQ=<Q?>!$M;%!553,MnO2SMo!t|'n!4{x,Mp!y8_!$;5~!$;5~!$;5~!$;5M!55P0O!$;5~!$;5FQQ!&@V~!&@V9!-t#$Mq!&@V<8!#[~'8!#g+-@f[fbfc!~S$p+020p!48k&2O@SMr!~beSMs!#<&a!#k^8!4%t'!&MT+Mt!#fO2!s+-@~f3QA0O4f2!&^c&!&MO+Mu!|me!#p|D!#p]f!0@eD!|%/EO!#p9~!#p93VQKCQ!#p/$1ZQ:S!&]&$MvQKI!s7$U!00sB!{vO!#p'2Mq!#oq>!{k@!{e'!3zn$0p+03o!{j%>SMw!{jeO4!#9%&QO2SMxQ:VQMnO1SMyO6!#;i6fO2SMz!sU&{O2SM|!#9n&z!#9n-}!#AD+!56h-!56Z-!#;l$O!#;l+!27r5MC!#;l$DQM\Q<SQ!56A$!4uJ4nQ!56%/M~O2!#?e`UQ!53q3\O!53qlM~Q?W!/{%+n!52T%!#AkbZQ?[Q!#AVf!4gi%?af]f1Q!5%I:0!#MG%N0O1SN1!#MG+N!4=R$N2!#c2_!s%%!#Kc2!&H-%A!#5}/N3!#5}B!5$I-!#6G[!&DtO5O6QKTO7SN4!#5N+q!#5HW!&k{0?sQKjQ1Yf5Q1Zf4!#rn%SN!4v~%f3f4O2SN6Q3Cf4Q!9sn$MO!&Ak<!#4~6N!#=^1;!x?%7!s5,Q!5%+/fCp+045O7!z:e!s+$!/u$;Mm!~`;1PQMlO1Q!5$o:n!#I%%!/tX'!5$a-!#4;$y!#4;+!5$S5MD!#4;$EQM[!}~$zQ!4fH7nQ!5#t/N8!#4;a@4Q!4{d-0O2SN9!w-e!u9${QN8Q!4zL-n!'?2%!#Pg^@;Q@<Q!#X-f!vVa>Q@?Q!#Umf!#5e%@!;[H&Q!4s4$N1Q!#59w!#4|D!4qw-!#4|Z!#4E,@IO8O8SN:!#4Ha@KQKjQ!#47$!#4-&8l!#4#2SN;!#4&C!#3p1!&Mh%!#3k&SN!9/Oe!s+$!4r0GMe!4r0$N=!#Uj+e!4r0DnQ1PQN=O1Q!4qx:!#cs$!4qx,!4qj-!sC$!4q\&!s1%!#4A4!2RJ$MFQM!%GV$WQ!#V+'!#V/$!4ot@f0!4>k2!u~$!4pw&!#VS/!$kM'N>!um-!s~5!#70$nO!0hW3N?!#5_`!#N0A!&`B+!'Ey,K!&`B,!'FS2{!$68+SN@!sE&!s/+!9DN'!s/+!sJ8!'E=1!s$'SNA!~,+!#O&f!0jc~!0jc~!0jc6!#P|~!#P|+!#ZIO!4n18!#QR~!#QR-4MQ!'AW$K7!'AP$SNB!&Va+6!:8^$!&U$%KDf6!sI%CQ!'Af$!z}$DQK9!s%$!'AK/7Q@h!'0_+NEQ1YQK!4}P%f<!'0|/NF!s=&:!&[U%af<!-&J&NGQK:!'A['=!#EG'H!#5|-f!5FJ$NI!#5z'N!%,n-NJ!'Av~!'AvH!#T7]fCfD!#]$0!#TA2!#]2%DSNK!#::dQ!4nw$N?Q!4m_-nQMn!-sb'!#]Ty!#]A,!#\j~!#\j~!#\jA@^O!#\j~!#\j>!#\_+p!#\_{Q!#[^f!0fl/?;!4lF2;Q@q!#P_%!<%O$!0Ln+?<!0Ln$NLQ!0L4$@rO2SN!0\}%!s<,S!#3I$NQ7eQNLQNM!sB,!0h+$@yO2SNO!0LV$NLO!4kFKrQNO!0LVb?<Q?<!%Dq%?<!0f;8NN!#Iwa!#@^<!#@a,K0!'^z84!$O]6O3SNP!#h92!4k4@7!4k4%7O2O4!6]V'@}f7!$P%-!&zT'SNQ!~sC!4iID!&z3D!'3v:6!$OMH!sd:7QKg!sdE!4gKD!4fv-!tPP!#[p9;O6Q!&y6/A!32|/SNR!#4V`i2m4__x!=AX$m!#4d/B!&xCC!+3V'`f0!#\G$Sf1!$HN&1`QNS!#=|-T!#J6$HQ1W!#]0$!&xx+!#t?%1ZQ8s!$QI$8pQ1Yf?QKZ!$<d%Zf7f!$<T$f8!#@N$8tO!&x<KSNU!#61Qm!#67-!s+$V!#Q2$!4g];;!#>h'!s0$!4gg8fCp!6jw%23p+042p!4gn&5OASNV!#7Fd!s+$!#Qr8MxQ!#l''YQ!#ke/!wm,W!#O$E{!4gn=!#Qo$!4gn,!4g`-!sC$!4gR&!s1%!#Qo4F!#Qo$GQM!1a40N!2t>+Mn!&[y$NX!t|-!4Cq4!#Sm$>!#P~5Y!#P~y!#OB~!#OB~!#OB~!#OB~!#OB`!4fn8!#D&~!#D&-NBQNCQ!#N^-NEQNFQ!#Mj$!#MY-NJ!#MP-!{`%Z!#MK~!#MKEQ!#L;jAHQNYQ!4f2-nQN>!#L;+!$3k~!$3k~!$3k~!$3k~!$3k'A!&N`~!&N`TQQ!&{C~!&{C'!$2^f!#T,~!#T,~!#T,~!#T,E!4gj+O!#T,~!#T,?1`Q:!'0_-!#T:~!#T:p@V!4hF2V!#T:<@S!#T:%!2|y&AOO2SN\!#T:%!2}7,@!#I;,!#TG$]Q7eQN[QN\!sO3!#TG$^!#TG%!2}`LAOQN^!4h8cSQ@S!#TG%@S!#TG9]!#TG}!#Sf,!#RiE!{],!#O&b!s+$!#NzZNT!#Nq0T!x\1Q!#MOfQ!#LF~!#w:1NW!#JC+z!#Aa%_!#JCEWO1Q!4fy:!#LA$!4fy,!4fk-!#LA$Y!#LA+!4f]5MG!#LA$HQM!1_j0NX!#LA-67O2SN`!t|/[!t|9X!#LA5a!#LA~!#LA~!#LA~!#LA~!#LA~!#LA\!4e~7O!#LA~!#LAXZ!#LA-!{`%b!#LA~!#LA~!#LA3[QNaQ!4eB-nQNX!#LA~!#LA~!#LA~!#LA~!#LA6]!{|n!#LAgv!#LA~!#LA~!#LA~!#LA~!#LA~!#LA5a!#7%~!#7%6!#LA8|!#LA~!#LA{AG!4@^2G!#LA<A!68j%Nc!#LA&!s4$d!#LA%c!#Kp+A!3Cv1SNeQ7eQNcQNd!sO3!#LA$f!#LA%cO!#LAKcQNf!4@EcbQA!68o&Ab!#LA9e!#LA~!#LAO!4eT+!#LA~!#LAC!#t$$!#Iq$g!#LL0g!#LL~!#LL~!#LL&_!#LL-!#Al$h!#JNE_O1Q!4eb:!#LL$!4eb,!4eT-!#LL$p!#LL+!1_N5M!3I?$MIQMW!#LL0`!#LL-1^O2SNi!t|/r!t|9`!#LL5j!#LL~!#LL~!#LL~!#LL~!#LL~!#LL\!4dg7O!#LL~!#LLXb!#LL-!{`%k!#LL~!#LL~!#LL3rQNjQ!4d'-nQN`!#LL~!#LL~!#LL~!#LL~!#LL6t!{|n!#LLgz!#LL~!#LL~!#LL~!#LL~!#LL~!#LL5x!#7%~!#7%6!#LL7;?!#LL~!#LL|Z!#LL2Z!#LL=y!#LL%l!#LL&zO2SNm!#LL%l!#K{,!3B_1SNnQ7eQNlQNm!sO3!#LL$o!#LL%lO!#LLKzQNo!#LLcyQA!,;M&Ay!#LL9n!#LL~!#LLN!4d=,!#LL~!#LLI!#Iq$p!#LL0p!#LL~!#LL~!#LL&h!#LL-!#Al$q!#JNEhO1Q!4dK:!#LL$!4dK,!4d=-!sC$!4d/&!s1%!#LL4I!#LL$JQMV!#LL0i!#LL-3_O2SNr!t|-!4?t4!t|%i!#LL5s!#LL~!#LL~!#LL~!#LL~!#LL~!#LL[!4cP8O!#LL~!#LLXk!#LL-!{`%t!#LL~!#LL~!#LL2B:QNsQ!4bl-nQNi!#LL~!#LL~!#LL~!#LL~!#LL5!4c^0O!#LL~!#LLI~!#LL~!#LL~!#LL~!#LL~!#LL~!#LL4!4dL+O!#LL~!#LLCK!#LL~!#LL|q!#LL2q!#LL<BA!#LL%u!#Ke%BBO2SN!6Y6%!s<+!4e[$!#LL1wQ7eQNuQNv!sO3!#LL$x!#LL%uO!3o2KBQNx!3o2cAQBA!#LL%BA!#LL9w!#LL~!#LLO!+cP+!#LL~!#LLI!#Iq$!3mn0Ny!#LL~!#LL~!#LL&q!#LL-!#Al$z!#JNEqO1Q!4c4:!#LL$!4c4,B!%Q|2B!%Q|+!4bp6M!,mz$MKQMU!#LL0r!#LL/jO2SN{!t|/!%Fe8Nr!#LL5|!#LL~!#LL~!#LL~!#LL~!#LL~!#LL\!4b97O!#LL~!#LLXt!#LL/!{`$}!#LL~!#LL~!#LL3QQN|Q!4aU-nQNr!#LL~!#LL~!#LL~!#LL~!#LL6S!{|n!#LLf!'}y~!'}y'!#LL~!#LL~!#LL~!#LL~!#LL-W!#7%~!#7%6!#LL8W!#LL~!#LL{B9!4<q29!#LL=X!#LL%~!#LL&YO2SO!;0$%!s<+!4dD$!#LL0O1Q7eQN~QO0!sO3@yO2SO2!#LL%~O!#LLKYQO2!#LLcXQBX!#LL&X!#LL8O1!#LL~!#LLO!4ag+!#LL~!#LLI3_O2SO3!#LL/O3!#LL~!#LL~!#LL&z!#LL/jO2SO4!#JNEzO1Q!4au:!#LL$!4au,B!sC3!4aY&!s1%!#LL4!4:t$MLQMT!#LL0{!#LL-4DO2SO!5YM-!4=F4!t|%{!#LL4O6!#LL~!#LL~!#LL~!#LL~!#LL~!#LL\!4`z7O!#LL~!#LLX}!#LL-!{`%7!#LL~!#LL~!#LL3hQO6Q!4`>-nQN{!#LL~!#LL~!#LL~!#LL~!#LL6j!{|n!#LLg7!#LL~!#LL~!#LL~!#LL~!#LL~!#LL5n!#7%~!#7%6!#LL8c!#LL~!#LL|P!#LL2P!#LL=o!#LL$!>?,$?cQBpO2SO9!#B$$!s<+!4c,$!#LL1:Q7eQO8QO9!sO3!#LL$;!#LL$O8O!#LLKpQO;!#LLcoQBo!#LL&o!#LL9:!#LL~!#LLO!4`P+!#LL~!#LLJjO2SO<!#LL0<!#LL~!#LL~!#LL%O4!#LL-!#Al$=!#JNDO4O1Q!4`^:!#LL$!4`^,!4`P-!#LL$}!#LL+!4`B5ML!#LL$MQMS!#LL/O5!#qr/kO2SO!&%O-!4</4!t|%5!#LL5?!#LL~!#LL~!#LL~!#LL~!#LL~!#LL[!4_c8O!#LL~!#LLWO7!#qr/!{`$@!#LL~!#LL~!#LL2C0QO?Q!4_#-nQO5!#LL~!#LL~!#LL~!#LL~!#LL5!4_q0O!#LL~!#LLI;!#LL~!#LL~!#LL~!#LL~!#LL~!#LL4!4`_+O!#LL~!#LLCo!#LL~!#LL|g!#LL2g!#LL<C7!#LL%A!#Ke%C8O2SO!+Q<%!s<+!4an$!#LL1CQ7eQOAQOB!sO3!#LL$D!#LL%AO!3RHK8QOD!3l,c7QC7!#LL%C7!#LL9C!#LL~!#LLN!4_9,!#LL~!#LLI!#Iq$E!#LL0E!#LL~!#LL~!#LL&=!#qr/kO2SOF!#JNE=O1Q!4_G:!#LL$!4_G,!4_9-!sC$!4_'&!s1%!#LL4M!#LL$NQMR!#LL0!%|u/1\O2SO!7eI-!4:p4!t|%!%|u5OH!#LL~!#LL~!#LL~!#LL~!#LL~!#LL\!4^L7O!#LL~!#LLX@!#LL-!{`%I!#LL~!#LL~!#LL3GQOHQ!4]h-nQO!%|u~!%|u~!%|u~!%|u~!%|u6C!+Eq~!+EqTQQ!+Sm~!+Sm'!#LL~!#LL~!#LL~!#LL~!#LL-M!#7%~!#7%6!#LL7<>!#LL~!#LL|~!#LL2~!#LL=N!#LL%J!#LL&OO2SOK!#LL%J!#K{,N!#LL2LQ7eQOJQOK!sO3!#LL$M!#LL%JO!#LLKOQOM!#LLcNQCN!#LL&N!#LL9L!#LL~!#LLO!/,[+!#qr~!#qrJkO2SON!#LL0N!#LL~!#LL~!#LL&F!#LL-!#Al$O!#JNEFO1Q!4^0:!#LL$!4^0,!4]z-!#LL$\!#LL+!4]l5M!5+Q$MOQMQ!#LL0GO2QMp!ti&]!ti9!7dA5OP!#L9~!#L9~!#L9~!#L9~!#L9~!#L9\!4]_7O!#L9~!#L9X!&pZ0!4]{k!#<w\!#L6k]QOPQ!4\{-nQOG!#L6~!#L6~!#L6~!#L6~!#L66_!{yn!#L6gO!#L6~!#L6~!#L6~!#L6~!#L6~!#L65b!#6~~!#6~6!#L68J!#L6~!#L6{CF!4^|2F!#L6=c!#L6%!5'y&CdO2SO!83?%O!5+7-c!#L62SQ7eQOQQOR!sO3!#L6$!83?%O!5+`MdQO!83?cCcQC!9U1&Cc!#L69S!#L6~!#L6O!4]5+!%1v~!%1vJ\O2SOU!#L60U!#L6~!#L6~!#L6&OO2QM}!#J8@OO1QC!%|W?!4]C,C!%|W2C!%|W+!4]#6MO!#K{$P!+=y%!4\c$!4Fi4nQ!4\P/OV!'OLaCvQCwQ!'O?jCrQOVQ!4XU-n!4XU%!'~p`QCzQC{!'Mkh!4Sp$!4SJ$=f1Q!4PG$!'Mk~!'Mk@!4O2,!'LxcD9Q!'LTBQ!'L3~!'L3'!+$9-!4N}C!|m$MfO1Q!4Nm:!|m%!4Nm,!4N_-!sC$!4NQ&!s1%!|m5P!4NQFQ!4NL'!sz$1~QD>QM@QD?O3SOWO4SOXeQOXQ!4L?+!3h=%1~Q!47O~!47O~!47ON44Q!46]YOY!si$!45e%!46R0!46G0!4676JRO2!s<6UO2Q!46@+O3SOZQ<lQM<QOWp!3dR$!+=Hln!+=H1n!+=H1n!+=H<SO[!46f43oQ1oQDPQDQQDRQ!4$x%!40f'W!s/'!402:g04:Ig04;WQ5jQJRQ60O2Q5i!s4$U!s4&m!}+$2]O2O4Q!4%;,O\QD!3u~$!+DWZ!+DF'M;Q!3x00O3O!3x4&JOQ!3v4&!3uj-!/~\$4!s=7tO4Q!3uy/!3sgDn!3uX%QJ!4-x&!sY-DfQJRO4QDg!tg$9SO]QLRQ3pQ!3s]3!s@$O4SO^O!3s]%Q!3sX1OYQOZQ!3sS'M<!'nY%O[O2QOW!3sS/O^!3sS$Q!3od<!3\0+2!+E7to!zm2o!zm2o!+E7JO_QDwQO]O1SO`!3o~7QDyQDzQO`!z'%8O3SO!<Qi$!3k_,!@SQ5Q!3Q{-0QO_QO]O!3PU5!@UY%4!@UY&!2gX%!3f'&O_QE1!to&bO!3>/%O_!sX%E4!s@&cO!3oGN!3t8y!wW-!s6/]p!3tX<!wW6dQ!wO0OaQ!3sV3!vv,1QOd!vv/!3s75OdQ!vW-d!s\&!vO9!3TBI5!wy&!si%SOe!2qyZ4f!2oJ&2!2qyN!3a:$Of!z/1!u?%!uC+!3o=?5!xpu2!xp22!xp22!xpLg!xp4!||+!uj3!x{03QOg!x{/Oe!x{5g!x{/g!s\&!x{3Q!3r`~!3r`%!vI/3!vI23!vILhQO`!3p,,OaQ!3uA0!v>04QOh!|;0!3ry+!3oZ&Oh!v>/!s\'!v>1!|3J9!|3&7!|3&i!|3[8!|3+6!|3O;!|3%j!|3N!xb+8!xbu5!xb25!xb25!xbJQO`!3o~,!|&+E>Q!ua3!xj07!uP&!3r+y!uP/6!uP26!{4Lk!}t0i!z\+!3pA&Ok!z\/k!uN%!z\4!v72@!3s-~!3s-C!v7/7!v727!v7Ll!}m0!3sR+!3p<&Ol!v7/l!uN%!v70!}kJ=!}k&;!}k&m!}k[<!}k+:!}kI!3o:2!#:l@!xO/!3p&&>!#BbA;!xX&=!xXu:!xX2:!xX2:!xXLn!{i0!3I%+!3pK&On!xX/!wr&!xX2!3rk~!3rk0!uj/;!uj2;!ujLo!{D0!3s7+!3pX&Oo!uj/o!uN%!uj-!{BJA!{B&?!{B&p!{B[@!{B+>!#:/NC!z^5!#:+@!x3'>!x3&@!x3u=!x32=!x32=!#:4K!zt-p!x0+!3p|0!3rhy!u6/>!u62>!zCLq!yz/q!y>%!yz0!z\%!3sP+=!3[nk@!3[n=?O!3[n1Q!-'J$!2tG4?O1O2SOrQ1!3g>%Q!sw<!1'E$!sr+Or!t1-1!3[n:?!3[n'!s_/!sq$1!3[h:!u4$^!sZ3!3[e$!3Y&:?O!3[b&!to0^!sZDj!sZ3!3[Y$!sZ?!3[V$!sZ0j!t6Dk!sZ3!3[M$!sZ?!'}s$!t60!-<G$!3ru-ag04<eSOsQ!<D0+[!wy/!wl'!,mV3Q9]!sZ-]!sZI!yl-!3%/%2]O2SO!'gC$!u@<M!w`4\!u@%!3FQ4SOu!#z9+!|M5!~y/!3|wy!~y/?!~y2?!~yLv!3py,Ovp!}h$O!3py3!3s%,!3_F4dQ!3t}01aQ!xV5@!xVV@!xVP!xK%SOw!xN&gO3QEh!3jjBOu!3jj&P!v]$!ue%!#@&+?!3b,g!3iq0!3b+~!3b+>!wiBA!wiVA!wiV!td&2!3cZ;!|e$5f0QEOQ:VQEO!3fh-!zH?!s%SNQ1P!t,$!wb,RO3QES!wb,UO3QEV!wb,XO3QEY!w2,[O3Q!4$G-]O3Q!4#u-_O3Q!4#K-aO3Q!3~y-cO3QEeQ!ztFQFIQ!3eX7!3\;,!3e>2G8QG:!xgDC!xgVC!xgTSOxO2O3SOyQ?|QG<O3Q!3V+%SOz!3_9'O{!xs/!3_93!3tz,!3^wcF5Q1PQF7!xm-F6O3Q!3sU,F9O3Q!3s',F;O3Q!3rY,F=O3Q!3r/,F?O3Q!3q],FAO3Q!3q3,FCO3Q!3pa,FEO3QFF!whDB!whVB!}Q]GO3Q!3q;8Q!3Zc=G@!#K;'!3W6%!#JW?!3V,B!#JN&!3Y_7FKQ!3Y1Y!C-]'4!C-]'!3Xj$!3XR$!3X:1GHQ!3Tv2!tv3QO{Q!3W}+!}B-Q1rQ!{5+!txVE!sd$e!||&O<SO|!tp$K!s+$M!s+$!3W10!3W$'H!#NM4SO}O2SO~O2SP0O2SP1!3V}&O|QP1Q!3Vx]EQOzQ!3Vs?Q!3Vn$CQ!3Vi'CO1QGZO2SP2O2SP3!3?S$P4!3,H$P!>^1$SP6!+lh$P7!s-&8!s-&9!s-&:!s-&;!1DA%!3i1$P<QGgO2QGhQ:>!3SL%EQOyQP<QG;Q4bQG=!3VP/EQG6QP;QG7!sC$9QOx!sw,!sJ,3QP:QG4!sJ$5Q1!3U4,EQG0QP9QG1!sC$2!sC2F|QP8QF}Q4bQF~!sC3yQP7QFz!sC${!sC3vQP6QFw!sC$x!sC3sQP5QFt!sC$u!3VP/EQFpQP4QFq!sC$r!3VP/EQFmQP3QFn!sC$o!3VP$Q!3VK]!3VF$!xR&!3VK&B!+l15C!+l1%P=O1SP!BJu$QQ2mQP=!s>%?!$71BC!#IE'P@Q7EQ7GQ3CQ1QQOt!$HT0SPA!='R/2!@/&4PB!='R/!sh0!sF$CQ!3UPA!-Vm5Q!3T}6P3O1SP!=r4-PEO!3T}6PDO2O!3T}0!zB$rQP>Q!v<DP@QPAQPBQPC!$:S:QGuQ!3Pk7P!,W]$!wm$HO4SP!$8;$!$8}X!v67PDQ!3Pr$CQ!~T%GO6Q!3PT0P!3@c$HQ1WQFPQ!3P39CO1!sM1!1WB+!vCkH4Q!3N1,PO1O1SPH!v/u!uz$1_QP4O1SPIQH8Q!#5c'J!1IQ'!v50!3;r5!v57!3;y/!v5l?Q!3K+,PO!3K+/PK!v>zPIQ!v'1!3K81CO1QHD!u[mEQHGQ!{ew!uD0!3G'3P!+Wf-PL!x:-S!{p5!y%0S!3Fq:!y%1S!1`4-!vLlMQHNQ!|&|!xj+_QP5O1SPM!|2$!#>g&N!y,,!vO/T!|25!vO0T!3D~:!vO1T!1[?-!vOlTQHVQ!|;~!|;%PMQ!v<1!|C+PE!3Bk2!|O$W!uXmXQHZ!|O~!|O&!uX'!3>]3P!-Y{-PO!x?-V!|W6L!sF11!yN?V!3>K:!yN1V!1ie-!vtl`QHa!|w~!|w&!yN+_QP6O1SPP!}#$!#H`&Q!yi,!vw/W!}#6L!sF1=!vw?W!3<X:!vw1W!1e@-!vwlgQHi!}G~!}G2PPQ!vd1!}O,L!}O,PE!3:E2!}[$j!ulmkQHm!}[~!}[2!ul'!27I3P!2A3-PR!x[-Y!}c6O!sF11!z2?Y!}c5!z20Y!35}:!z21Y!1tJ-!wDlsQHt!~'~!~'2!z2+_QP7O1SPS!~3$!#Se&T!zM,!wG/Z!~36O!sF1=!wG?Z!~35!wG0Z!342:!wG1Z!1pM-!wGlzQH|!~S~!~S:PSQ!w41!~[,O!~[-L!~[,PE!31w2!~g$}!v$m~QI1!~g~!~g:!v$'!~o5!+`o-PU!xw-\!~o6R!sF11!zn?\!~o6L!sF1^!zn?\!3,j:!zn1\!2$;-!wlkI6QI7!#37~!#378!zn+_QP8O1SPVQH8Q!#_v'W!{1,!wo/]!#3?5R!sF1=!wo?]!#3?5L!sF1e!wo?]!3'w:!wo1]!1|f-!wol=QI?!#3_~!#3_@PVQ!w\1!#3g+R!#3g,O!#3g,L!#3g+PE!3%d2CO1QI@!v<mAQIC!#3s~!#3s@!v<'!#3{4V!#3{-X!y;-_!#3{5U!sF11!{R?_!#3{5O!sF1^!{R?_!#3{4!{R0_!2}W:!{R1_!258-!x<lHQII!#4C~!#4C@!{R+_QP9O1SPYQH8Q!#m;'Z!{m,!x?/`!#4K5U!sF1=!x??`!#4K5O!sF1e!x??`!#4K4!x?0`!2{d:!x?1`!223-!x?lOQIQ!#4k~!#4kHPYQ!x+1!#4s+U!#4s,R!#4s,O!#4s,L!#4s+PE!2yQ2CO1QIR!vPmSQIU!#5#~!#5#H!vP'!#5/4!3_A-P[!yW-b!#5/5X!sF11!|6?b!#5/5R!sF1^!|6?b!#5/5!|6/b!#5/4!|60b!2uD:!|61b!2CA-!xdlZQI[!#5O~!#5OH!|6+_QP:O1SP\QH8Q!#{d'!2kz+!xg0c!#5W5X!sF1=!xg?c!#5W5R!sF1e!xg?c!#5W5!xg/c!#5W4!xg0c!2sc:!xg1c!2@d-!xglaQIc!#5w~!#5wPP\Q!xT1!#6#+X!#6#,U!#6#,R!#6#,O!#6#,L!#6#+PE!2qP2CO1QId!vdmeQIg!#63~!#63P!vd'!#6;4!0oL-P^!ys-e!#6;5[!sF11!|r?e!#6;5U!sF1^!|r?e!#6;5!|r/e!#6;5L!sF1F!|r?e!2mC:!|r1e!2RV-!y4llQIm!#6[~!#6[P!|r+_QP;O1SP_QH8Q!$3A'`!}5,!y7/f!#6c5[!sF1=!y7?f!#6c5U!sF1e!y7?f!#6c5!y7/f!#6c5L!sF1M!y7?f!2kP:!y71f!2PI-!y7lsQIu!#7'~!#7'XP_Q!x|1!#73+[!#73,X!#73,U!#73,R!#73,O!#73,L!#73+PE!2i=2CO1QIv!vxmwQIy!#7?~!#7?X!vx&g04=B!ul$fKO2!#7R2_!#7R-a!zB-h!#7R5^!sF11!}a?h!#7R5X!sF1^!}a?h!#7R5!}a/h!#7R5O!sF1F!}a?h!#7R4!}a0h!2b{:!}a1hQ!2bk,!ygl~QJ0!#7r~!#7rX!}a+_QP<O1SPbQH8Q!$D52c!~',!yf/i!#8%5^!sF1=!yf?i!#8%5X!sF1e!yf?i!#8%5!yf/i!#8%5O!sF1M!yf?i!#8%4!yf0i!2aE:!yf1iQJ!#i}tJ5QJ6!#8I~!#8I`PbQ!yL1!#8Q+^!#8Q,[!#8Q,X!#8Q,U!#8Q,R!#8Q,O!#8Q,L!#8Q+PE!2_82CO1QJ7!w4m8QJ:!#8]~!#8]_!w4+J;O>!ujT!2Y$A!u-6OAQO|!2Y4&P0Q!2Y/=F!2Y/'A!2Y/0O~Q!2Y&7F!$lStCO!$lS0!s6-!$_i+!$lSFPdQ!2Y>'QJBQ!2Y+&J!vH%!2XV&O}!2XV2PdQ!2XK%JFQJGQJHO6QJIQ!2Vj'!2V82!s=$!2V1/!s+$!2V%%!s+$`!2TxGa!sLH!2Ulc!tl$!2Wu$!%b?$!2Uy$!BYT$g!s+$!BY%$i!sp$kf0O1i2n1sn200112n01021112c1112I!sQ$ni2o3A1!%`Q$oi2p3A1!<I|$pi2q3Z!2U|%qi2r4C2!tR&!%yF$ji2s3C5!sG%!2Vu$si2t3C!st&ti2u3C4!sY%ui2v4Wlb!sN%vi2w3P1!%ac$wi2x2P!2W$$x!ut+0!vB9i2y2P!$]b$y!vH7!sR1z2P!t2%z!sR?2!sR${2U!}<%{i2|4UPB!02L$|i2}4UST!AVU$}i2~3US!s3%~i303FR!vg$30i313Pz!wS$31i323Pza!s3$2i333Pin!s3$3i345Pstrm!s5$4i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H!vR$39i3:3HGR!s3$:i3;3_H!ul$3;!v@D3<3_H7!sS$<!sSE=3_H6!sS$=!sSE>3_H5!sS$>!sSC!xcD3?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H!yf$3A!sSEB3_H1!sS$B!uwEC3_H!s3$3C!sSED2_H!sR$D!zhD3E3Hfl!xv$Ei3F3HIN!s`$Fi3G4HOUT!s4$G!uDEH5H!zG%013H!tqEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2RF!wB$Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!{+EZ2HC!sR$Z!s+$@i3[2MF!s2$[!t8C!sL$A!sLH!}_F\3HR!tY%\!sSC!wNC!sl$C!sLHD!xBE]2Zs!sR$]!sxHP!v/HQ!sLHR!x/C!v{%i3^2MP!s2$^!w/E_2M!}E%_!tRH!#65E`3Hpb!sS$`!syHD!syEa3Har!sS$a!sSEb3Hsc!sS$!#Cd?!{X%c4El!AAk$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;@$fi3g3HR!|j%g!t/Eh2H!#8&$h!u>+0!u>9g04>_f9O1g04@9f9O1O6i3i4Hp1!st$3ii3j3Hp!s3%ji3k3Hsg!s3$ki3l3Hlv!s3$li3m3Hgz!s3$mi3n3P1!#@_$ni3o3P!st&oi3p3HRG!s3$pi3q3HDI!s3$qi3r1X!s1$!2wI$Hi3s2m!#=6$si3t4reg!vS%to").
Qed.

(* ===== +0x848: after flush_pending, the early return or the block test ===== *)

Definition pend3_pc (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrU.f_deflate + 0xe2c)) : word) else ((waddr! (AddrU.f_deflate + 0xf1c)) : word).

Lemma fpret3_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_pending X < 2 ^ 63 -> ds_status X = 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x83c)) : word) m s6u_rom) (mkst R (pend3_pc X) m s6u_rom)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hpd Hst. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_status C8. rewrite Hst in C8.
  unfold pend3_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 16%nat
      [false; true; false; false] [RVal (ELit 0); RVal (ELit 113)] NoBounds (@nil Z). 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X]. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ===== the header from +0x264 (status 57) to flush_pending(strm) ===== *)

Lemma gz_blk_w : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 10 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (gz_st X)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x83c)) : word)
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hgz Hlv Hsg Hp0 Hp10.
  destruct (g57_blk regs m HRG P13 P10) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A19 & A1 & Hfr1).
  destruct (call_crc0 R1 m1 m X _ HDI HRG1 A11 A1 ltac:(apply ret_ok_even; reflexivity))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
  assert (B19 : getr R2 19 = zw strm) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  destruct (gz_hdr_blk R2 m1 M2 X HDI2 HRG2 B10 B19 Hgz Hlv Hsg Hp0 Hp10)
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C1 & Hfr3).
  exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HRG3|]. split; [exact C10|]. split; [exact C1|].
  intros r Hr.
  rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
          (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
          (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
  reflexivity.
Qed.

End Walk.
End FXG.
