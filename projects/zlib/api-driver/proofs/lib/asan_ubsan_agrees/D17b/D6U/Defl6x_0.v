(*                SPEED edition (             ,           ) of D17b/D6U/Defl6x_0.v md5                                  (     's): proof-only (    ): the one sentence `destruct Hst as [..]; rewrite E in *; [ pro_x 69 | .. | pro_x 103 ]; <tail>` (11 s) becomes the destruct + rewrite sentence, then one bullet per status with the same pro_x, the tail's steps one sentence each, in the same order (                    ); statements unchanged. *)
(*         (Part D, unit E, E15 W3,           ): deflate()'s entry and dispatch at a gzip header state (EXTRA_STATE
   69, NAME_STATE 73, COMMENT_STATE 91, HCRC_STATE 103; a call that returned mid-header), on the set-16 UBSan image:
   - [pro_ax] the prologue +0x0 -> +0x88 (deflateStateCheck's bitmask test takes GZIP_STATE's path);
   - [dhx_blk] +0x154 -> +0x854 (not 42 / 666, then not 57);
   - [hd_blk] +0x854's test to the state's body ([hd_pc]: EXTRA +0x870, NAME +0xacc, COMMENT +0xc34, HCRC +0xd80).
   Kit from Defl6w_4. NEW. *)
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
Ltac2 kr_t_Defl6x_0 () := KReplay.lz_vm "#$}cC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6U8Defl6x_03FXG4Walk3hstC:!s~Z8ZlibSpec6zmodel<DeflateState9ds_statusI!uv+4Init5Logic2eq00C8!tH[PropExec4getrK!vZD!wo>1Z!wh/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!xE\!yE+9DeflKit6u7DI_init!szj6uApi8DEFL_K6u!s{o9!s{$FR!s|l!uu$2DI!{'83and00!w{_7BitsLib2BR!u#e6Segs6u8s6u_segs!uypFdC56Stdlib6ZArith6BinInt1Z3mul!#3Kx>ds_lit_bufsize!uGpRZ!#5O|window!t-y7ds_prev!t+}head!t+}strmI!#75>0!w^~_!y]`!t-@<ds_hash!t1$!#;:9x00!s@29Datatypes6option00I!#;\Z6CatSim6msteps!#<Mgmkst!#4Gk7s6u_ro!#:8e!#@W$u_13FRM!#6~_RomRead9rom_clear!#5<<sub!sC=pow!xH<4bool!#8v`9!#>e$Tac6reg_inK!t;<list!#@a3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#<Pf6BR_out!#B@g;dsl_scalars!swh:dsl_arrays!#4Kk9TreeM!s0$tree_len!t{i9dsl_pendA!y;f6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#D-7notK!#7vB!|Yg5cell!x+i8p!#@+%!u/<3na!#3G>!sE$1!zel6ZIface7arr_len!s~xget!#Mpjprev!srkhea!{_aZ!#4>&z!#4>i!sw'9zsl_inpu!#>;e<DeflBlkApi6u:zsl_outA!#N_p6RZmisc!syo3CST!usr5rod!unq3GDo!|@s3arr!#GHx8cs!yk&!#A};ad!#Pu<6of_natC!#6o;length!u2y:cs_out_!#N7{<cs_avai!|,$!uz<2le!#]a?1!#:F76eq_ind!z8o<region_facts!t}>t!#4>g6zp!#CCc!sr'5zp_in!v&o9dsh_flush!s|o8!#AP$_iC4!v|&9micromega;ZifyClasses;rew_iff!zY$!xl2Peano2lt!siB5mkrelI!#>0?0!xS34Znat5Nat2Z6inj_lt!#du72eq01I!tN5:ZM!tY,!sw$!vN$!#S#=!#L$$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#QCA1!sxA=!sx0C!xo<4find!#94;3fs!#9Q,5Lists7ListDef3nth!#4&[3D6S@!#>E,_free3ZRF!tY=snd!#n5@;bv_unsigne!#7|j6uApi5dpu_S!sxo8dpu!#nMn!s{$6dpu!#7jl!sy,za!#Gdip_zalloc!tpuf!tph8zp_zfre!#jpe!#_q'9frame_img!#d'8or!#fX]!#Gw86zrh_S8!#D`<modulo!tDr9zrh!{9$8!t#r7zrh_PB1!s}r5zrh_O!xXn7dfh_img!#h-d9u64_range!{=h:zsl!}0'!#Ykd4cell!#SUl!|~%!sulstat!}uf4DS6u9ds6!#7L%!|Y;7add_0_r!t@j;!t@&atus!#42nmask_!w~$!#4268!#Lv$_rC3!#<L$7tactics<f_equal_help!#Fg=9is_nonneg!#?M59SatDivModCZ_mod!sP&!sW'!vx;>pow_po!t#'!#6;7!$,b$0!sj<:pow!sf&!#GE?2!#DVD2!#DVH!#EHE3!sIE4!#MGoapart_ij!|s_:FillWinMem5!sv$!#C~p:zr_!#S@$sK!#EC96Forall02I!#4q^!#s6$8sideco!$,|b!st+c_deno!#T6_!#tx+3mkE!#G&<app!t5i6NoVa!#j[`!ss,2F!#wmi3F0'K!xOo1K!$@I?5Instr;branch_!sX&!|6_!$9n+4e!#3>$!sto!tjq;!w0p3!stf6!~c%!u^a!th45!xrT2!sXT5!#Y:E8!sJF7!#;/75False!#4\`!$AI-ed!#;V?3!twF6!#;WH3!#EHe<cell_read_a!#g&<9mod_small!#`eA9and_morph!sOB6eq_if!#{&88!#b9$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#c7Dapp!x'F5!#?jD7!#L5d3rdn!#~FC1!$Pj:?!s<26BvBase=bytes_le_to_Z!ubF3!#?8B1!#>Be9scs!#>Cn=!tj%_of_rev!#gh73a!#:Ks3!u3i7pins_okI!tjo!#5Rkvv!u\i8vb_go!#Ayk8f!sup7rg!su$I!#='l!#GRf7flat_ok!sqf6sok_ok!#3EJ>Riscv!sE+8store!tXb!w5,>symex_!s{'!#=[2!#sw%e!#s5Ee!#82A7!#u-%!#`l<to_na!#46i8!y]&!zTj;!vE&ou!#|ef!#X-'4dfCu!#Dae9sym!#\0$!$]qA3!|egsentry00K!srm1I!u{p!~Pg3run!ySj!uZ$!ti%!$RH=N00!#s+@5bv_eq!#4{fregs!#4{j_reg!#8Jjchang!$D+`!st-sr_pi!$Fc`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#D/d!vF+_lo!#m^\7CatExec6wbytes!#H/RZ_to_le_!sc%!#bhm9DI_st_top!uQdD!$:3$_!tz0!$079x!#IXa!#Q;$@cell_write_other!#t=qB!t--same_!#=Y`!$Yx&@!$Yx'_!x|&!wA\StoreOk<!sn%_grows!#mf;tra!#39g6s!$K-c!#4y+:!$['$_sub!y$g!s7$_out!vy'!sze>!sz,refl!ttgsub_franges_here".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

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

(* the stops of this file's +0x154 runs: the +0x854 header-state test, the four header-state bodies, the block test *)
Definition dfCx0 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x848)); (addr! (AddrU.f_deflate + 0x864));
       (addr! (AddrU.f_deflate + 0xa9c)); (addr! (AddrU.f_deflate + 0xc04)); (addr! (AddrU.f_deflate + 0xd50));
       (addr! (AddrU.f_deflate + 0xe2c))] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx0 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

(* the four header states (deflate.c EXTRA_STATE 69, NAME_STATE 73, COMMENT_STATE 91, HCRC_STATE 103) *)
Definition hst (st : Z) : Prop := st = 69 \/ st = 73 \/ st = 91 \/ st = 103.

(* ===== the prologue (+0x0 -> +0x88) at a header state: deflateStateCheck's bitmask test takes 57's path ===== *)

Local Ltac pro_x st :=
  run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 44%nat
    [false; true; false; false; false; true; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].

Lemma pro_ax : forall regs,
  hst (ds_status ds) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DI M M ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_0.FXG.Walk.FRM M regs /\ rom_clear M AddrU.img_lo AddrU.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6x_0 ()) [] "#:>$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003Lg004dS1?p,2dsO1O1g006DS1@Q1=g006^S1Af1g007eS1BQ!tN$8HS1C!t<$!ta$DO1S1Eg008fS1Fg009BS1GQ15Q1EO2dO3O2g009eS1Hg00:oS1Ip,1p!tw%JO3Q!t;$Q1Af2Q!t1$Q1CQ11!t+&KO1S1LQ1FQ!sz&L!sz&Q1Hp,5flushO1!sl/3!sl-!v0,M!si-M!si$S1N!sl&2sp!si14!si-3O1!sa-!s7%!sf&OO2p,2raO3g00<;p,3ROMp,3memp,1Sp,1pp,2zp!v{$!t{'!sX$!tB$g00=OS1Pg00>dS1Qp,2HHO<g00@:S1R!suC2spQ1PQ1Q!sI'!s+%2dsO<S1Sf0Q1Sg00AIS1Tg00Adg00BkS1U!v8'!s%+1!y`71!s/11!vh+VO1S1WO1!s$'S1X!s,%YO1S1Z!s?,!s<%[!t=71Q!sO5\!tf:1Q1Y!sR1O1S1]g00D=!v6=O6S1^!v[1g00ELS1_g00EiS1`!{Z&!tE$!|?$aO2S1b!vg/;S1cQ!v]$GN!wVXg00H]S1d!t:&g00J=S1e!s5,K[S1f!s5,M9S1g!}C'?S1hQ1TQ1@g00NWS1ig00O5S1j!u1+!s0'O3S1k!sR%Q!sM$PUS1l!sM+l!sM-m!sJ%Q!uw-`!sE-nO2S1oO2S1pO2S1qg00R8S1rQ1>!s%$r!~x%RRS1sQ!#46%8!wZ%tO1S1upB1000S1vQ1v!vZ%S4S1wQ1Ug00T=S1xp,2fxf:!|s$<!xd-1!y5-1!s5@!zI&yO1S1z!y',{!y>3!s=%|Q1FO3S1}!wZ+UDS1~O5Q!tZ'1!tZ4!tH8!t-920!t-%21f0Q1~O5S22O3!wS$!}{Mf0f0!}s'23!vV%VUS24!sJ$f0f:O!s<&WdS25f0!|<4!s%5;!to'6!u$37O1S28!}#=!s+%XO!ue89O3S2:!z''=Q1A!v^&!#5v$8O1S2;!v1&<!#6a%1S!yt$2=!s]9M!sU&>!sU$g00Y2S2?!v=&C!u@$S2@O2S2AO1S2BO3S2C!sq9E!sq&DO2Q1JO3S2E!sO9L!sO&F!#9B3S2G!uT<WO1!s^&HO2S2IQ1HQ!#<,,O3S2J!sc<2Q1VO1S2KO1S2!tN'M!tN$Q2?g00YOS2NQ1MQ!uc%OQ1MO2O1S2PO3S2Q!t#<3!td+R!#:2'S2S!sV$6Q15O1S2!#3N%YlS2Ug00ZLS2Vf0g00[YS2WQ2TQ2>Q!s/&<!s/'M!s/'H!s/&!tB,z!tB&!s?41Q!}O$2X!sG&g00\9S2YQ2TO1O3!s$,S2ZO2g00\YS2[O3S2\!#=\,f1O2S2]Q1Af<f1O2O3!#3_$i201rpB1120g00]9S2^Q2Wg00^FS2_Q1iQ1iO2S2`g00^fS2a!s9%Q2AQ2@O4Q2YQ2`O1S2bO3S2c!}Q%f0O3S2dO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1cQ1q!w0$hQ1pQ!#6$/!#5Z%Q1wQ1U!#3t'>Q!#49&Q1~O5Q!#35&!~V$Q!~Q,>!s=&!|z$!|I%!{\%!{9%!zd%!z,%!y2%!x`%2TQ!vh+!v_%@!v_/!vZ%Q!ud=!u_'!uZ/!uQ%TQ1kQ1o!uZGB!uZJB!uZkD!uZd!uQ%TQ1mQ1n!uZGF!uZJF!uZkH!uZdmQ1ng00_F!u>$[Q1\Q1]Q!#A`2Q!#A</f=O<!#9q$`Q!s]/!#:t3dsO8S2e!sR%abQ1U!sI/2dsO4S2f!sE%c2S2!#@w&!s8%dO!sW/p!sW+h!v&$^!ts-3memO3S2i!s_%e^S2j!t8,g00fhO3S2k!s_$j!#>3'h6S2l!#KA$Q1!~\$m!#@Z$iIS2n!w/$u!~m+1g00ibS2oQ1tO1S2pO3O1Q!sM21O1Q!s@%S2q!#4M&31x!wa$3S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2!tp$eQ2x!z,GK!z,JK!z,kM!z,c!uQ&TQ2fQ2w!uZGO!uZJO!uZkQ!uZd!uQ%TQ!{5,2v!uaGS!uaJS!uakU!uad!uX0TQ2hQ2u!uaGW!uaJW!uakY!uad!uQ%TQ2iQ2t!uZG[!uZJ[!uZk]!uZd!uQ%TQ2kQ2s!uZG_!uZJ_!uZka!uZd!uQ%TQ2mQ2r!uZGc!uZJc!uZke!uZdmQ2rfVQ1h!#;V$jDS2y!#<:'g00kMS2z!#;?&!#JL$g00l[S2{g00m:S2|!s8$mYS2}Q1iQ!#WV'O2S2~g00o1S30!s@331O7S3!#:b$!t>/10IS33!t>'MQ2{!s%$|O1O1S34Q!t2&e!sp-5Q!t,&!s;/6O7S37!t,51US38!t,,!sx,f!sc-9!sx'!s;/:O7S3;!vD$12a!sz+Q!#bp&!#TH%1SQ!#Y{+6S3!#A4$142!#@/,2zp!sK-4S3=!sK%5A!sH93S3>!sH%6[!#\8W!sr-<S3?g017n!s7$!wZ,!v],!um,!s]-5S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!|-Gh!|-Jh!|-kj!|-c32Q3FQ1TQ37Q3E!uZGl!uZJl!uZkn!uZd!uQ%TQ3;Q3D!uZGp!uZJp!uZkr!uZd!uQ%TQ3<Q3C!uZGt!uZJt!uZkv!uZd!uQ%TQ3=Q3B!uZGx!uZJx!uZkz!uZd!uQ%TQ3>Q3A!uZG|!uZJ|!uZk~!uZd!uQ%TQ3?Q3@!uZFp+01A!u]I!sQ$!u`jp+01C!ucd?!#:x$9>S3G!u7%O1Q1T!#;--!s7$Q2^g01:S!#;;?!#:P,8!#;G-O3S3H!sk$!#U%%Q!#gH'PO2Q1PO3S3IQ2rO2S3JO2S3KO2S3L!wFME!wFME!wFnG!wF`!s]%f0Q!wA-3L!wD53K!v#MI!v#MI!v#nK!v#h!un51TQ3HQ3J!uwMM!uwMM!uwnO!xxj!uc$1TQ!{u$!ulMQ!ulMQ!ulnS!ulj!uc&f0!uh$!#{Q%Q2~Q1_Q1M!#{r,2S3MO3S3N!sL,35!#|:/3O!sA-9!#|-/3P!sA%g01;cg01=7!#4_,1S3QQ3QO3S3R!sh+g01>VS3Sg01?3S3Tg01?SS3U!sA%@3!sf/O2S3VO1S3Wg01AT!t%1XO2S3YQ3YO3S3Z!#6r$C7S3[g01CSS3\Q!sI%]Q3[Q3WQ3WO2S3^O2S3_O2S3`O2S3aO2S3bO2S3c!y,JV!y,MV!y,nX!#:5cNQ3cQ1TQ3OQ3b!ucJZ!ucMZ!ucn\!ucd!uZ%TQ3PQ3a!ucJ^!ucM^!ucn`!ucd!uZ%TQ3RQ3`!ucJb!ucMb!ucnd!ucd!uZ%TQ3ZQ3_!ucJf!ucMf!ucnh!ucd!uZ%TQ3]Q3^!ucJj!ucMj!ucnl!ucd]Q3^g01D1S3d!#:J&i!#^+-Q!#`F2!#_0&f0Q31O7i241z!sx$4frQ3MfEO6!sfHQ3M!sg$Q!tG%35!tG3!#`O-34f0Q36O7!t8&o!#;r+fB!t?2!s^1!sO,!sf$!t<'9!t<48!t<3:!t<+l!#<m+f?!t<3!#a>0!$:P+3:O7g01DM!$B3R!#__&2HHO<!z+$TQ3[Q1P!sD$O2Q3[!sN%!$0v$!$-n%1Q2!$@S$3eO1S3fO2S3gO2S3hO2S3i!sn,3\p,1SO2S3j!s5$S!#bL$!$6F@K!t%%k!$6I33lO2Q!t7%mO2S3n!t7%g01EfS3oQ3\!xo+!u0$Q3S!y$,3M!sc&O2S3p!tq/!x3+!s[+!xD+!s[0q!s[18!s[3!wc+!#B^$!#A{'2!sj-r!sj0!#}6&!t|,!#}G,!s[,s!s[0!$J-'2S3t!s^&!s:'!vy1z!vT%uO1S3vO1S3wO2S3x!va&yO2S3z!t%/g01FBS3{!yG$!uP/!s8'Q3YO2S3|!th+}!sb/GNS3~!sb+S40Q3o!se$!s;'!#i/%3Q!v1/4!sR$!s0$3O2S44O2S45O2S46O2S47O2S48!#~y$3iQ48!#5{H22!#5{K!s@+!#5{e24!#5{c!uZ%TQ3nQ47!ucJ6!ucM6!ucn8!ucd!uZ%TQ3pQ46!ucJ:!ucM:!ucn<!ucd!uZ%TQ3qQ45!ucJ>!ucM>!ucn!$;Hc!uZ&TQ3rQ44!ucJB!ucMB!ucn!$;Qc!uZ&TQ3sQ43!ucJF!ucMF!ucn!$;Zc!uZ&TQ3zQ42!ucJJ!ucMJ!ucnL!ucd!uZ%TQ3}Q41!ucJN!ucMN!ucnP!ucd}Q41g01HY!#Dtc!#D%%!$P2%2S49Q3[!s6'Q1C!$c4$4:O2S4;O2!~[&h!sa$!#z]$!w0HT!w0MT!w0nV!w0d!#}9Rp+02X!ucMX!ucnZ!ucd!#}BRp+02\!ucM\!ucn^!ucd!#}KRp+02`!ucM`!ucnb!ucd!#}TRp+02d!ucMd!ucnf!ucd!#}]Rp+02h!ucMh!ucn!$2bd!#}fU2l!ucMl!ucn!$2kd?!u`$!#yF/!ukK30!ukL30!ukm32!uk`!s]%f!#|3n34!v#M4!v#n6!v#h!#|3e38!uwM8!uwn:!xxj!#|3X3<!ulM<!uln>!ulj!uc&g01IoS4<!#Fw]!$I-&!s%$34O1S4=O1S4>O1S4?O1S4@g01KDS4Ag01KoS4BQ4@!sV&4@O1S4CO1S4DO2Q3oQ1C!$oc$4EQ2;O2S4Fg01LGS4Gg01LlS4HQ1iQ4BQ3TQ3og01MKS4IQ4@Q4Eg01MmS4J!sH$EO2S4KQ4DQ2;Q!s:%!sw%LO<Q2Yg01NGS4MO1g01O3S4NQ!s3'SS4OQ1i!s3$P1S4P!s3+OS4Qg01Q3S4R!s;'Q^S4Sg01R=S4TQ4Tg01R]S4Ug01S=S4V!#~=$ShS4W!tf,Xg01TKS4YQ!s<%!th%ZO4g01U2S4[O7g01URQ!t6&Q4UO2S4\g01V4f0f2Q4JQ2Ug01VfS4]O2S4^Q1@!s9%WFf0f2O2Q4]O3dg01X2Q1iQ3\f1O3O4S4_i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q4Ff0i287__arith!s<$8O4O>!$df,1XQS4`Q1i!ug%XnS4aQ2`Q!xm$YJQ1P!$f^%sp!yt1O6S4bQ!$q7'3\Q3\O4S4cO4S4dO3g01Z\S4e!sF&4dO3O3Q1!|V$3[!#g%'g01[9S4fQ1<f0O2S4g!yg%4gQ3xO2O2S4hf4f1f2f1!sG%iO2i292Hx!|,$9!s+$!t#$4hQ2q!|k$9!s+$3Q!|0a4CQ4AQ4B!s/$!{N-yO1S4j!xk&kQ4GQ!{D1Q4I!sY$j!z~&4jO2!{7'!{+%!zr$Q!zz&Q!zu&Q!zp&Q4Q!yV,SQ!z\$Q4UQ!zR$!z7&!sy%YQ4ZO4Q4[O7Q4\Q4_!y/%!x{%!xr'kf0!xg6Q!xb'Q!x]&CQ4bQ!x'%lO3Q!w~,l!w~1!#j{+!wp/|!wp%mf6f1Q4i!#4i%!wb/m!wb2g01[c!wX3HPO4Q3o!#q>'g01]5!sK=!#mr,g01^J!sP840g01_]!sB81!wu$3\g01a0S4n!#l|,o!uQ$!s8'Q2OO2S4p!t7$b?!ssCcRS4q!ss-r!ss$q!ss1s!ss$d`!zaSp,2HFO:g01f5S4!#pa&!%&--!#t[19!#tD/4uO2S4vQ4uO2Q28!#pD$1!%,DC!s%$3v!#u;2!t#/wQ4vO2!uL$fOQ1P!uI/!#3E3p,2HLO8Q1!$6B%geS4xp,1S!|f&yQ3\O3g01hE!sqPQ4x!#se+!sq%z!sq'i^!sqK!#wD%l!yu-k5!scQ!#tF,g01lJ!xUZS4{Q25!}k&28Q29!uA$m]S4|!#?C%LQ1!yg$}!$HT$!#vu$4fQ1<Q4}O2S4~!}_&~!z8$O2Q!sa+M!%'_%2;!%@T+2;!%Az%S50!sx550O2S51!sx%51!sx4N!%+Y07O1S52O1S53!t0,53!t0+4!t064O2S55!t0&5!t04O!%0A/!t'%6O1S57!t0-7!t0+8!t068O2S59!t0&9!t04P!u:052!{E$5:!t,-:!t,+;!t,6;O2S5<!t,&<!t,4Q!%2R0DO1S5=O1S5>!t0->!t0+?!t06?O2S5@!t0&@!t04R!wK1D!u7%A!t,-A!t,+B!t,6BO2S5C!t,&C!t,4S!u71KO1S5!u<$E!t0-!%IT&S5F!t06FO2S5G!t0&G!t0&g01ni!$f6Gp+02PO7g0209S5H!$,I,!$#C,2@O2S5IQ4D!#7o+O5g021A!t3LQO7Q!t-;!#63'!z=%J!w+%KO2S5L!tC$q!tC/2P!tCLR!tCA3uO1S5MO2S5NQ4Dp,1S!t0$3_!#3d3ds!#L8$5!sv2!tB$3\O2S5OQ4D!#<7+5!$1{%5O!s+$!s[,f0!sN1pB0124f0p,1Sg0250S5P!tX$1O6!s^/!t8$!s`0g025Q!tx:>!tx92!|`$QQ4>!%<<,5g026d!sO&4{O2!vR33\!#:v9!%C;'!s8/!%E|$5R!#:t15S!s3/TO2S5U!uF$C!sk42!t::!s28!s%M!t4I!%CL2!s$uS5V!w:$89S5WQ1=!%R{+!s3$@Q1=f0Q1HQ3S!%<=%2S5XO1S5YO3i2:1b!yJ$:g028WQ1i!si%!sl'Q5X!#GU%1=!#RN$Q1HO2g0294Q3VO1S5Z!#3I%3WO2S5[g029YS5\!#>,15]Q!$3-%\!s7&^!#4%&z!#SQ&!s+%S5_Q5\!yw-`Q3jQ!sU,y!sU3ag02:JS5bQ1MQ3fO2S5c!#E`&!}E$d!tp'f!#50$3\Q3g!sl3e!sK&!sY%fg02;2S5gg02;NS5h!t&%f1O3pB0000i2;2Ha!vY$;S5iQ5fQ5g!t6'!t'/!sF$jQ!tl%!wD%kQ!ta+2@!ta+2O!ta3l!s|&!tL%2@!tL,!tF'm!tF0!sh0!sF$nQ1i!#LG2g02<2S5oQ1if1O2S5p!#LQGg02<PS5q!xz$3O2S5rg02=3S5sg02=ZS5t!sL%>=S5uQ1iQ5r!#T>&!ul$vO3S5wQ!s-%x!#M7Ai2<4__x1!u_$<!tB$@Q1if0!#G{$f0!s{&y!s-&zO3!uj$<f0!{d&!#Mt$i2=7__sat73!s7$=i2>!s7&4!s7$>i2?!s7&!tO%?i2@!s7&!tZ%@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C4cstr!s4$CO8!#=#%[Q2>O2p+03WO6!#\j%!s@'1NO2Q5YO3g02>`S5{!#[{_|!$E9'!#Ry$!s7,!yu+1!%^D&S5|!#R{82|!|n$!~L$!#9{$}!s}+!sd&!~j'!sr,~!#S@h!t>$60Q!#Zb'!t1,61!#SSB5|!#SS+!uw'!u-&2{Q4DO1S62!#V#+3O1Q53O2S63!v#:!uk25~Q62Q53!ut&!sb%4!uoc61!ud,!sy%5!u_C63!#V4,@g02@5S66!#V&%2|g02AB!#[a?67!#VK$68!s['!ua&!s?&O2Q!zHd4@!zC,4!#55+4EO2S69!z9?5}!#bX$Q4K!v{d!ya%X!vpD9!yQ44@Q!yD'4E!w`&:!#\=9!t|&!y5&!y&e4XQ4YQ!xwF:!xw/Q66Q!x@+4@!x;-4t!#T,%!#B~'!#MT&RO1O1S6;O3S6<!sN>!#Ge$6=O3S6>!sN=11Q5D!#?w%6?O3S6@!sP=11Q2K!#@N'6AO3S6BO2S6CO2S6!$'cI3a!#mJLa!#mJmc!#mJ`+03]Q6<Q5!~V$6;!vA$!ufH!%;&6S6E!ui:cO3S6F!ulE!uT&IQ1Hf2O1O3S6G!u~H!%;H>S6H!v%FB0124!#LG%!y<-!#LN/Q5QQ4>f0!#LH&S6If6Q6;f0!#L>0!sN%Q6;O5g02B[S6Jg02C<S6Kg02DJS6L!sR+g02EVS6M!y0$g02F`Q1iQ2WQ1i!#EL$!#@C$A!s9'!$8~%!s=%!#FT+!#fp$!#bi+!s6%!#b++Y!~C$!%^y/6Ng02G=S6OO3S6Pg02HJS6Qg02ISS6RO4S6SO3S6Tg02J]S6UQ2[g02KkS6Vg02L]S6W!#s$/!s%e62O1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rg02MkS6sQ3\O1O4S6tQ2WQ6KQ6UQ4]Q!uw$O9S6u!#3N&!%me$6vQ6rO2S6wQ!sb-x!sb%g02PGS6yg02QUS6zQ6rQ5M!#Ux,=O1S6{!so%|O3S6}Q6zQ6WQ!tm%~Q2;Q2@O3S70O2S71!s}+RaS72Q6rQ2@Q4DQ!w]%!u@$73O1S74O4S75!u8,2[Q6VQ74!ts-76!sE&!so%5K!so,!sj%7O1S78O4S79!so48!so/:!so1M!so&!w-$7;O4S7<!sg4;!sg/=!w12Q6uQ6vQ7;O2S7>!sP/?!sP'yQ6zQ7;Q3\Q2LO3S7@Q!vB%A!t[,!sE%4DQ6rO4S7B!tS/g02SoQ6r!sB&C!s\02;!~'$sQ6;O1S7DO4S7E!sd2TaS7FQ6sQ5MO1S7GQ6sQ2LO1S7HO4S7I!tw0!u8&Q5T!#Vz01Q!#VG/7JO3S7K!u@&L!vu-!sf,4D!tC$VO1S7MO4S7N!vz36s!#F<'1S7O!v]/PQ2YQ6KO1O3S7QO3S7RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7ZO3S7[O3S7\O3S7]O3S7^O3S7_O3S7`O3S7aQ5ZQ5[Q5]Q5_Q5`Q5aQ5cQ5eQ5iQ5jQ5kQ5lQ5mQ!#O}7Q!#On+g02USS7b!#@78!#BUD5r!#@N%S7cQ2oQ4T!sz$V7S7d!szU5rQ5sQ60!sz&O6S7eO8!#AQ:!#P?$S7fQ1i!#EP$f!x;$g!#PO%1!#n4%2V[S7h!#Sp%7i!#:e,<S7jf0!#87'fVO2!#BI$!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!%bQ&ig02W8S7kQ6S!#4U$7lQ!s4&!y'&2S7mO3O1eQ!#:@,!sG$tO4eQ6J!yq$TQ6xQ7`fH!#B3%!sj&wO2Q7mO3!sc5x!sc071Q7_!y4Q!#V67XB!wW$oQ1if2O2f!#F\'O4S7n!#Fa'!yP9g02X`S7o!xpVt!s+$!#VS$!#W#$!&2B%2S7p!#|j&uO2S7qO3S7rQ7q!xR$YDS7s!zM/t!t7H!#W^&3wO2O3S7uQ7sQ7!sl'O7!{:'Q!uC^!t2'6|!t2%vQ7s!u_07p!#Xy$7wQ4!~[$!#Y%+!t,E7!#Y^%7y!s}-!tA'5MO2S7zO3S7{!uJ+!|`Ci2D4__x!#C<$DS7|Q!$#o%!#{0+f1!wK&}!s-&~!}1$80!sH%f0!vo$S81Q7}O2!#Kd$!s@%1!u}$S82!so&2!#Zt$83!#a8$84O!$ls&83!sA&5!s^%!uB$86O2!#^8/<!s+$DS87!#[U%!~+,;O3!~+T!uZ+7l!tw$!s1$!}8%~O2S88!tu&9!tu,8!tu&:!s]&5M!#G'$!}`471!}`15Q7^g02YkS8;!#F\,!#p=0!s0,f!#Jh&!sB,!#^j&!sK-0O3!#Ge%8<!#8sj!#7[F!}0+!#7TA8=!u++f0!t|%1!s>$>f0!#s',1!x$SS8?Q4x!#Hs-!$y6$_Q2;Q3T!#[a$8!wo$AO2S8BO2S8Cg02[;S8!w6/8BQ4!$KP$!#hR$!$,i,8EQ!$,i/!sk%FO2S8GQ1TQ!sF3!tQ/!yM%HO2S8IO2S8JO2S8Kg02[^S8LQ8EQ8F!s+$Jg02\GS8M!s4$EQ4Jp-0Q8EO2O3Q4G!}B&3o!v_$!vs$3!s4%!#9z$\mS8NQ3o!$6j$O1i2E1y!sM$E!sS%S8O!yt7!$5@&!ue,Q8BQ8Ig02]KS8P!tF&!s%/2N!tR/!s19!sJ$!t#$J!tn%^1S8Q!t|+^TS8RQ2N!t|&4O2i2F1m!sc$Fi2G1n!s1$GS8S!vi$M!#bt&!~j$TQ8AQ8HQ!tl81_!tlE1_!tl/Q!tg'Q8RQ1_!tb,!t]%!tX'U!x=%Q4LQ8@Q2;g02_8S8V!#[{%!s%%3TQ3T!tD:4H!#eP&Tf0O!#S,&3S8W!$9Z,S8XOBOBS8YO<O6S8Z!~'N!#n?$!z'%[!#n?+8H!#`0'8I!#n?18\!#n?/8H!#n?38]!#n?/!sh0!sF$^Q!#3K@!#>i;_]S8_!#3g77c!#4%C4Yg02`AS8`Q!#h0'!y4%aQ1<O3S8b!#>Q&8c!#=f,!t@:!#FqB!#?J/8dQ8cO7S8!#E{D8f!tg$TQ7gQ3of0!$98$8g!%#N%[!$DS$2S8h!}r$!$&m%S8!#F+08j!#5{-!#F,Pi2H!#o0%9!s7$Hi2I!s7%8!#b>$I!#6G$O4O3O6O8Q1rQ4N!&&<$8kQ8!&ET'sQ8kO1S8lg02`dS8m!$&4,H!#;v&Mp+03bQ6PQ6QQ6RO4S8n!#G=$8oQ2@O2O1Q4DO4g02ajS8pQ8k!#?$$qO3!#Gv'bLS8rf0O1Q7kQ8nQ74O2O3O2i2J2bs!vx$J!#<V65!#<V06Q7]!|LMp-0!{/X!yh;7cg02cI!sB7f3O6S8sO7S8t!#E?+!ycDi2K4__p!#v/$KS8u!u%&!yt$!y\%vQ!#LV0!s+$KS8wf0Q4p!yY-T!#AZU!#L`&!#AO%74!#Ka%!#LH576!wQ19Q7\Q!#@|/!$0v0!s0,f;!#@|&q!#@|4q!#@|5x!#5wM8=Q!#?V$q!#?V]yQ4x!tl-!#>K$zQ8!uE/!#?32!$E%,8{Q!$E%/!sf%|O2S8}Q1TQ!sF4IO2S8~O2S90Q8LQ8{Q8|!s+$~Q8M!s/${!#>k&{!#>kA8O!w97!#>A&q!#>A1Q!#9z%91!w%O[Q8\Q8]Q8^Q8fQ!#4h$!w~+U!#SoSH!s+$!#4R5!#4J-8lQ!#4=48oQ5K!#3w'Q!#3h+Q!#3c08!#3c$!#3]<9!{21:Q7[!v/OuQ!}5%s!u~-S!}5f8!}5>:!u%1<Q7Z!}51!$9u&p,1Sf:!}%%!$:m$!|{&!s?$!|u,92!|uU!$9K$!u^SS93Q!$Jn%!|%$94Q8D!s5&!|c'jQ3o!sH-5O2S96!s@2IO2S97O2S98Q8LQ3jQ95!s+$7Q8M!sO$j!|E&3j!|ED!vI'!|9%!uO$!|339!|3Z!#9jn8d!#XKPlO2O3S9:Q7sQ!#B#$8aQ10Q3eO1O3S9;!#A$&9<!#Ay-!#A,D9!#OT$!#@p&0O2S9>!#Uz+lO2S9?!%Ce$9@O2Q!#@~19A!yT%!%Re$!#39~!#394M!#39E;O2S9B!#3<@<!}91=Q7Y!y8N7fQ7j!u{%fW!#b|]!#33&!u$$C!#36;=!t{1?Q7XfI!sh1>!#bg:7?!sc1AQ7W!#3W0!#YS&!#vy$LO2S9D!$?R&!tg$E!#YL$5Xf0!#y='4S9F!#cVbQ!#c8C!#`n:!#a}B!|B%!#agy!vA%GO3S9H!t5$!#aNH!#a@%r!#a#K!s+$DS9I!v\&4tQ!#`X$9?!#`N5!td%JQ!#`9&85f1!#_{99K!#_{%!z~$<!#;3U5OQ!$K\,!#`+'9C!tU$Q!#_n&!#_c$9CQ3\!#_c:A!z\1BQ7V!#;51!~wBf1!~n=!$M2'!~i-!z|'L!#<`-p!$Mc1!#c4+8!#Fn%!s@,!#Fm&!sI+!#<u,M!#FlU!ts+!#<zUN!$_|/!#<]$OQ8!u?-!#=++tQ3o!sR3PO2S9Q!sE7IO2S9RO2S9SQ8LQ3tQ9P!s+$RQ8M!sT$t!#=6&t!#FUD!vv4!#[w&!ur'2S9T!#=H1U!#=H~!#=Hi!#nW$!#<w,V!#<wQ!yr%TQ!#<m$81!#<c%X!#<c5Y!yB-p+01R!#<hi!~&1!#<vF9B!~/%!}-<8o!#<k@B!~S1CQ7UQ9!%y/&7lQ7l!#:g6C!s\1EQ7T!#G\0!$3G%Q6;f0!$7E0!t#$6;!}a,!$Fpf6;O2S9ZQ5sQ9!$s5C!tQ'Q6;O!$D2'Q4xQ6;!#j23>O1S9[O2S9\O2S9]O2Q8DQ6;Q9]!#Qn/!tO%^Q3o!sC%O2S9_!#]Q$!s<+!t&/1aO2S9`O2S9!s0$bO2Q8LQ9^Q9_!s+$bQ8M!s/$^!~:&9^!~:E!uJ$!~-&6;O2Q9]Q9aQ!#hj^!#g}'8TQ9\Q9`!#gr_!#gA-9[Q1aQ!#g<M8WQ4>Q1a!#4_&aO2O<OBOBS9cO<O6!#fT%!vt%d!#fT+9`!#fT'9a!#fT19e!#fT/9`!#fT39f!#fT/!sh0!sF$g!{#D!#dx\!{3-!#BB?ZQ4Y!#K^/1:!#K^$h!#BU+!{u<!za5C!sf$S9iO2S9jO2O2!|5'i2L6__sat!s6%Li2M!s6%!#;x$M!#JcO9BQ2;!#4k$>!#Jc>D!#VvBE!#4=0IQ7S!#3\`9GQ7sQ7z!#3QB3[Q2LQ5M!v?,Q3[!#I~&HO2!s1'G!#BP8I!u-1LQ7R!#z0k!#I<P!$,IL!$+~$S9k!s-&lQ7s!#H\&8O2!znH!$,{%wO2!{K$k!#J:n60!t,&7J!#Tb$m!$'|,!$+m%9n!$+mHx!sa,!s}+5T!s}%o!#J[KS9pQ!$+K10!$+C$9q!%$104wQ9q!#Jl/Q3\!u?$S9r!sa&!$rR%9s!#Ox%t!$&F'9s!sA&uQ5U!#K62S9v!#K0%f!#@<T!$'|-m!t^$!#Jv17m!v6%!{L8L!{L1NQ7Q!#>k0UQ4DQ5VQ5Vf6!#>k%5!wG$!~k%5V!#>kp5VO2S9wQ5sQ9w!#>kH!tk$!#>k05VQ8B!#>M$!s1$!#>M/!t1%xQ3o!sN'S9y!#>M%!s<+IO2S9z!#>7%xQ9y!s+$zQ8M!s/$x!#>7&x!#>7D!tn$!$_8&V!#_X1!#Ha/!#:J}w!#:JHwQ4YQ!#yj'!#:7A!vK'!#x<$!wF'!s+$L!s+$!#9h%S9{!#9kI!#9J$!$>p'!zv%!#]]BM!#9xBN!{J1!$Eq'!w6D!$CKV61!$CK1!z|B!$eQ&3\O3Q!$C-&!vj'S9|!#^B3O!#jO=PO4eg02cmS9}!ue%O2O6!s$Eg02dNS9~!st0!$Ic%tQ7aO3O4S:0eQ:0g02e[S:1!sB$!tM-8n!'6&$6K!w$$!s/%!$JP&!$K$+!$Kt&!$LT'!$M#+!$ML&!$Mo+!$NB&!$Nu'!$OE'!$Op+!$P@&!$Ps+!$QC&!$Q{&Q!$S'&Q6t!xi'!$WS-!s$1S:2!s3/3f0O4Q!v8/8nQ:!v,$4eQ:4g02foS:5!wj$!$o[&cQ2DO2S:6Q!'Oh$T!sD3FO2S:7!'=-2:8!sQ6>O2S:9Q5YO3S::Q5gO2S:!%l2$3aQ:5Q:8Q:;p+03`!s4$:Q5gf7Q1FO4O4!%=l$!sx%:6Q1H!$$l+c!$$l-:<!$$l$:=O1!u#/!tr$Q7kQ:<Q6WQ6pO1S:>O2!sL29!sL+g02gJQ6~Q6sQ2@O1O2S:?!sV&5g!#9{$S:@eQ:@eg02hXS:AQ:<!ub&WQ2_!$%r$ifS:BO2S:C!%Hp%:BQ1EQ6rO4Q2WQ!s=0LQ:>!s=6MQ:?!';W$:C!x_'S:DO3S:EeQ:EQ:!%{w$!#pz'1!%?&H!s%~!s%127O1!s$~1S:FO1S:GO2S:HO2S:I!xA$!#;m&2AO2S:JQ3oQ2AQ!sM%KO2S:L!sM&49!vX$!$ak%4EO2S:MO2S:N!sn'!#^j0!si%OO2S:!&Q[$!$>q4!wI%:F!tm%QO2S:RO2S:S!sV'!$#<1!sI%TO2S:U!|%&VO2S:WO2S:XO2S:YO2S:ZQ:5Q3jQ:H!$/o~!$/o@8dQ8sO7S:[!#^7+d!#iQGKS:\!$/J+9>f!|d$]Q8h!$/J5:^f0Q3m!#s}&g!#i'V!vA~!vAAsQ9<O7S:_!vA+!#Iy@r!$yN+!ys%`!#b?&:a!vyKb!vy+f1Q9@O2S:c!$9{$!sy%d!w'7ef0Q3j!w'^O4Q:5Q:LQ:Y!s/$JQ:K!w?~!w?B!#f:@q!$>50:f!{/&g!wlI!$>u%!#EW&!w^Kh!{Y,3[Q4uf0O2S:!%1?$:j!#[7&s!#qo5KS:kf0Q3h!#qr$+01k!{l~!{lw!{\C!#jj/:lO7S:m!|AJwQ4YQ!|6+!wSKn!|3/3[f0!#kF$:oO2S:pQ3oQ9s!|>$!wS7qf0!x1%!%3v$2S:r!w`_!|I&NQ:XQ:5Q49Q:!#sUN:\Q:^f0Q4;!%'f'!&jE$!tVS!y8~!y8h!#Zf%:!#[='!#Z`,!#6UFX!y:Rs!y:4!tJ$2!#6K$4E!y39tf0Q49!wQb!y%&PQ:WQ:5Q3tQ:O!y%V3y!#s?/S!#<&~!#<&vVO7S:u!xS+!#;JLv!#;J/XO2S:wQ!#;@8xf0Q3t!vFc!ww&SQ:VQ:5Q8EQ:R!vZ~!vZ+t!#BZUy!t=&8v!#BP9z!$Jt2W!yO~!yOw!$Up/!#BPLQ!#3`+!viJ{!y~/8g!~z':Q!~z9|f0Q4o!vwa!z$&UQ5g!z$${Q:T!~yOyQ!xN%!$F5-V!xN~nQ:{Q!up%r!tAaO4!#U['!#Ua,!#OD%g02k4S:}!#Uc%d!#Uc/~Q6nO2S;0!#wA$;0Q:GO2!#dP$!#P,':}Q:~Q6oO2S;!%Gb%;1!sO>pO2S;!%>l%;2Q4E!sO;qO2S;3!sO&3!sx=73O2S;4!sO&4!zN%!sO87O2S;!%ef%;5!sO'!#W5&!#W;%;6eQ;6eg02l>S;7Q:~!#W6%4HQ1iO2S;8Q2a!#{V%6nQ:GO4S;9Q2WQ!s@0o!s@&:!s@4pQ4EO4S;;!s@4q!sZ&<!s@373Q:QO4S;=!s@47!s@&>Q2YQ;8O1S;?!#]^/;@O2S;AeQ;AQ1FQ5geQ5geS;Bg02mMS;C!xj&e!xj/;DQ;?O2S;EeQ;EQ:5g02n\S;F!#aP,!s\$f!s\0GQ2ag02ojS;HQ2UQ70Q2[O4S;IO4S;JQ1TQ!si/!sV$Q!sQ%6}!sQ&KO4S;L!sQ?7@!sQ&MO4S;N!sQ@K!sQ&OO4S;P!tO@zQ6~Q5M!%4m$;QQ4]O4S;!uN$S!s_E!#[|'2KO1S;TO1O1S;UQ5MO3S;V!st&WO4S;X!stH6{O1S;YQ;UO3S;Z!sg&!uC$\!sgE9iQ;YO3S;]!s_&^O4S;_!tHH;TO1S;`Q9iO3S;a!sg&bO4S;c!v#I9O1S;dQ;`O3S;e!sg&fO4S;g!sgE2;Q;dO3S;h!s_&iO4S;j!#Zv$;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2Q:5!#P-&EO2S;tQ3[Q5X!$hC$;u!#<Z~!#<Z%!#RzP!#{8'S;v!#<9I;w!tj&!#Ri+tO2S;x!#<65;y!#Rl0mO3S;z!#9ERS;{!vW~!vW+!#Q~JxQ7s!#tW+S;|!vWK}!vW'pQ3[Q9u!y+&~!vW6<0f0Q!#Qc,mO3S<!$DlS!&&8%!wk$!#u9$;G!%&,$<2!#~e$<3O2S<4!sJ$SQ<!%+B$!tf%<5O2eg0316S<6Q;GQ70O2eQ2Up-0Q4e!|N&;IO3S<7g032AS<8!|s04`!sK09O4Q!sp%<9O2n010!s#$20101eQ;JeQ:5Q;LQ;s!|T,5NO2S<:!tn&!#fN'6|!tt+;!y1~!y1+[!|bO!%1g+!y-I<<!y-'!'9U$\Q86!#El7<=!#P84UO3S<>!y/S!vR~!vR+u!vRI!%6S$!#~6+!vRJ?!vR'wQ3[Q82!%jv2!vR+@!#PD4!vR$A!vRS!|[9rO2S<B!%59$<C!$0B'<B!zb,O2e!{^&6}!|P7KO3S<DQ!|K<!sF$E!|K,E!|K6L!|K%NQ;r!$Sb1!$K?&9D!|?&F!$S#'<G!#n[%<F!#WYV!#lX'i!#J@TS<!#ov~!#ov&!#l<J!$['$!zBTI!zB'c!w#$J!zB<J!#kz/iO3S<K!vPSO4!$O,2!zK47;O2S<L!%kn$<M!zK,L!$ZR$!zK17@!zK7MO3S<N!zK=!sF$O!zK,O!zK6N!zK%PQ;q!#7p,UO2S<P!vH$r!zI&QQ!$6u_!#@Q%!$;x&!$-l;<P!$6_'!{//!tJ`!$>=$!yI+!tJ=Q!$3c8S<R!#3U6!%K7'<SQ5TO2S<T!x5,S!$;i$!x52K!x57OO3S<U!x5=!sF$V!x5,V!x56P!x5%SQ;pQ!$$?%!t|'2A!#5H%WO2Q;uO2S<X!sG&!#L<$2S<YQ!&Mt%33KS<Z!tW,1HQ<WO1S<[!$5t$4]O3S<!zr$!%+\MQ!#\xn:fQ:lO7S<^!#`4+!%3m\!$DB&7zO3S<_!#DW&<`Q;|!$C]E<!&O>$TQ:iQ:oO2S<b!wC09s!wC&cO2S<dQ;~!$Bq1<e!$f{&+01mO2S<f!zA-!#>_H:5Q<YQ<\!|4a7z!v/$v!|4DY!$9,'<gg034KS<h!yH,<WQ4D!#MR~!#MR4<`!#8TJi!#L}+<!#i-6<jQ!#LaT!#L^~!#L^R!{5$<_!$LQ$<k!#;qWl!#Li/3SQ<cQ2;O!#C=<mQ!#L]TQ4Ag035`S<nQ2!&&I&DO!&M|'3!&4V&<o!%xy+<nQ3TQ3[g036:!s]+!&#<,!&V<j61Q7s!&V4E<o!{r'O4S<p!&UU+<WQ4gO2S<qQ!&UQ%SQ<WQ8@O2S<rO2O2S<sp+02If1g036\S<t!sa-fQ1<f1O2S<uO2S<vQ3oQ<uQ<rO2S<w!#cE$!s<+!t%%2;!#c$%<xQ8LQ<vQ<w!sJ3!$`e-;O1S<yO2S<zO2Q8NQ<vO1!$K$@<uQ<u!$K$%!tg%{Q<rQ<z!$aF83S!$aFD!sJ$Q!%J:73S!%J:9<|Q<W!vE$!tX%WO2Q8@Q<yQ8XOBO<O6f0O4Q<x!#:?P!}O6!${WD!#9pV<_Q7sQ7p!ys+!#7<?pQ4YQ<!$Xm5!tIW9k!tIT9l!tI+S<}!#3JGD!xr'!#;O$SQ5y!#;L%~f1!#r+&3SQ<~!~A%=0!#kY&3[Q7}f!#~L%2Q7~!{8$=1!#3|3Df0!|4&:O2!$Wy$8O3S=!$W|Si2N3Hx!}{%NS=!$OG&!&_y%O8!#ox2!u-$2!uE%=4O2Q<5!}E&!#Az%Q!#Au1=4O1g037CS=5Q2?Q2@!%/\%S=6!#B/%!#DQ%!#D-0;QO4!#DZ4RO3S=7!#DZ<!sF$8!#DZ'=8!#DZ5S!#DZ$XQ;o!#DZ5;UO2S=!$Zx%<W!%M:&=:!sO&!#i&$2S=;!uf:9O1S=<!#D],==O2S=>!#D]~Q4UQ!#D>p!#z[$!v'%?O3S=@!#DI&=A!~=G!$X',!#DsC=B!s^$!#Dh3!tL%CO2S=D!wT$c!wT&!#Dp/=EQ!#DbX=;Q==!#;n`=?Q!$jBG=;!#Db'=FQ!#D]-=9!#D]~!#D]7=A!#A@I=G!#D]+=D!#A05=H!#D]~!#D]~!#D]-=@!#D]$=I!#D]V=J!#D]2=C!#D]?=K!#D]V!#B;-=9!#B;$=L!#B;+=9!#B;$=M!#4]$N!#B;%Q!#B6'=9!#@C$=O!#AJ%=MO2S=P!#7e$!s<+!sr%!#B+'=QQ8LQ=OQ=P!sJ3<yO2S=R!#At$=OO!#AtG<{Q=MQ=R!#Ai_<|Q=9!u}$J!x/$9!#A88=Q!#A8~!#A8]=@!#?mS=I!#A84!#?u]!#6Y$S!#?u/=!&X-%=TO2O2Q!#?\6Q!#?GT!s+$NS=U!#?@I!th%V!#<n$=4!#8@%!za$!#<`:VO1Q!#?C$5M!sf$O1S=W!#?C?V!#?C6WO3S=X!#?C<!sF$Y!#?C+Y!#?C5X!#?C$\Q;n!#?C6YO2S=Z!uS&!&mh&S=[!#?C&Y!uv&\!ua:ZO1S=]!#?C-^O2S=_!#?C~!#?C{!v'$`O3S=a!#?C'b!|HG!#?COcQ!#?C8!tL$dO2S=e!wT$C!#?C7f!#?CZ\Q=^!#?Ca`Q7sQ=?!#?CC\!#?C+g!#?C0Z!#?C~!#?C8b!#;~Jh!#?C,e!#;n6i!#?C~!#?C~!#?C/a!#?C%j!#?CWk!#?C3d!#?C@l!#?CcZ!#?C%m!#?C,Z!#?C%n!#4]$o!#?C4Z!#?C%p!#?C&nO2S=q!#7`%p!#>w,Z!#?C,rQ8LQ=pQ=q!sJ3!#?C$s!#?C%pO!#?CKnQ=s!#?CcZ!u}$!#?C$Z!#?C9r!#?C~!#?C^a!#?CTj!#?CpYO2S=t!#?C0t!#?C%u!#?Cvv!#?CJ!th$w!#<n%V!#?C-!#<`:w!#?C';U!sf$O1S=x!#?C?Z!#?C6[O3S=y!#?C<!sF$z!#?C+z!#?C5\!#?C$_Q;m!#?C59iO2S={!uS&Z!#?C'|!sO&9!#<a&}!ua:{O1S=~!#?C,>0O2S>1!#?C~!#?Cz!v'$>2O3S>3!#?C&>4!|HG!#?CN>5Q!#?C7!tL%6O2S>7!wT$d!#?C6>8!#?CZ}Q>0!#?C`>2Q7sQ=`!#?CC}!#?C'>9!#?C0{!#?C~!#?C7>4!#;~I>:!#?C+>7!#;n5>;!#?C~!#?C~!#?C->3!#?C$><!#?CV>=!#?C2>6!#?C?>>!#?Cc{!#?C$>?!#?C,{!#?C$>@O2O2S>A!#?C4{!#?C$>B!#>a%>!sV$C!#7`$!s<+!sr%!#?C'>DQ8LQ>BQ>C!sJ3<yO2S>E!#?C$>BO!#?CJ>@Q>E!#?Cc{!u}$!#?C${!#?C8>D!#?C~!#?C]>3!#?CS><!#?Co!#6Y$F!#?C/>F!#?C$>G!#?Cu>H!#?CI!th%I!#<n%w!#?C-!#<`9>I!#?C+Y!sf$O1S>J!#?C?]!#?C6^O3S>K!#?C<!sF$L!#?C'>L!#?C5_!#?C$cQ;l!#W`6`O2S>!$<V%={!#?C&>N!sO&!$Wv$2S>O!ua:MO1S>P!#?C-QO2S>R!#W`~!#W`{!v'$SO3S>T!#?C'!|HH!#?CO!s^$!#W`5!tL$WO2S>XQ3[Q>6!#?C7Y!#?CY>OQ>!$@;a>SQ7sQ>2!#?CB>O!#?C+Z!#?C/>M!#?C~!#?C8U!#;~J[!#?C,X!#;n6\!#?C~!#?C~!#?C/T!#?C%]!#?CW^!#?C3W!#?C@_!#?Cb>M!#?C%`!#?C+>M!#?C%a!#4]$b!#?C3>M!#?C%c!#?C&aO2S>d!#?C%c!#>w+>M!#?C,eQ8LQ>cQ>d!sJ3!#?C$f!#?C%cO!#?CKaQ>f!#?Cb>M!u}$J!x/$M!#?C9e!#?C~!#?C^T!#?CT]!#W`p`O2S>g!#?C0g!#?C%h!#?Cvi!#W`J!th$j!#<n$>I!#?C,!#<`;j!#?C'9!#:Q$O1S>k!#?C?a!#?C6bO3S>l!#?C<!sF$m!#?C+m!#?C5c!#?C$gQ;k!#?C6dO2S>n!uS&M!#?C'o!#?C&d!uv&p!ua:nO1S>q!#?C-rO2S>s!#?C~!#?C{!v'$tO3S>u!#?C'v!|HG!#?COwQ!#?C8!tL$xO2S>y!wT$W!#?C7z!#?CZpQ>r!#?CatQ7sQ>S!#?CCp!#?C+{!#?C0n!#?C~!#?C8!$sxJ>|!#?C,y!#;n6}!#?C~!#?C~!#?C/u!#?C%~!#?CV?0!#?C3x!#?C??1!#?Ccn!#?C$?2!#?C,n!#?C$?3O2O2S?4!#?C4n!#?C$?5!#>a%?3O2S?6!#7`$!s<+!sr%!#?C'?7Q8LQ?5Q?6!sJ3<yO2S?8!#?C$?5O!#?CJ?3Q?8!#?Ccn!u}$!#?C$n!#?C8?7!#?C~!#?C^u!#?CT~!#?CpdO2S?9!#?C/?!$6%$S?:!#?Cu?;!#?CJ!th$<!#<n%j!#?C-!#<`9?<!#W`+`!sf$O1S?=!#?C?e!#?C6fO3S?>!#?C<!sF$?!#?C'??!#?C5g!#?C$j!%>{%1TQ!%,b$>n!#?0&?@!ui&!%-{$2S?A!uN99EO1S?B!#?0,?CO2S?D!#?0~!#?0H;v!{GG!#>BN?EQ!#>B';x!vP$x!#>+6?F!#>+Y?AQ?C!#>+`4ZQ7sQ>t!#>+B?A!#>+'?G!#>+/9EQ4DQ!%/}~!%/}TtQ1iQ9n!#;J$?!$w8W?I!#;J29t!#;J@J!#;Jb9E!#;J%K!#;J+9E!#;J%L!|w%M!#;J39E!#;J%N!#;J&LO2S?O!#;J%N!#:~+9E!#;J,PQ8LQ?NQ?O!sJ3!#;J$Q!#;J%NO!#;JKLQ?Q!#;Jb9E!u}$J!x/$E!#;J9P!#;J~!#;J]9n!#;JS?H!#;Jo!#;3$R!#;J0R!s=&S!#;JvT!#;J=!%7s$?<!#;7,!#8g:<3!#;7+!$6A$O1S?U!#;7?h!#;76iO3S?V!#;7<!sF$W!#;7+W!#;75je!%PB1!s$,g037cS?X!t+0!%M8$!t/$O2S?YQ;IQ2WQ?YQ;K!s/'M!s/'O!s/'R!s/'W!s/'[!s/'^!s/'b!s/'f!s/'!{2$?Y!&'B:S?ZO4S?[eQ?[g0392S?\p,2fxQ1Ug03:DS?]!'Zw877O1S?^!%{a/?_!uR$UQ2[!s/&4]!s83!s/5!sJBYQ2U!u57S?`Q2WQ1sQ:BO1Q8pQ:BQ74O2S?a!s?68O2S?b!s?6!{R$c!s?56rO2S?d!sX6DO2!s<6MO2Q2Y!s<'O1O3S?e!t}/fQ:DQ;@Q?Zp+03gQ6NQ6O!%Ot$Q1!,cT/g03;TS?gQ6sQ20O1S?hQ2W!tc$W!'s~%!s4+!,vC'?i!s<'~!sE,4=O1S?j!s7->O1S?k!s7-?O1S?l!s7-@O1S?m!s7-CO1S?n!s7&7;!s@,6!}+$o!s7'r!s/&:>!s8'sg03<cQ1!-Y%'?pO1S?q!sr'D!s/'O!s/'M!t+-^!u_/6_!s40`O1S?r!s7-aO1S?s!s7-bO1S?t!s7-cO1S?u!s7-d!sx0e!s40f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!&;Q$!yC$3!s$ES?v!sEAwQ2Wg03=AS?xg03>MS?y!%P/%4DQ?u!&1c$?xQ!s=%;d!s=$t!s=3`!s=$s!s=29i!s=$r!sT3Y!s=$o!s=3UQ!'aY$4DO1!sB2!'au$?i!&3'$?x!ut3S?zQ?^Q!%ZW$!%[p'!%[_'!%[N'!%[='!%[+';>Q!%[512|Q:Q!tN%!s=0!$|X%!sB734!s=84=!s=9>!s=9?!s=9@!s=9C!s=9D!s=862!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!%c80!s$cS?{!t7$HQ70!s/&6}!s8'@!s/'K!s/&;Q!s/'V!s/'Z!s/']!s/'a!s/'e!s/'hQ2YQ;H!~J5|!s1,!tC$!#AN$;HO2S?~Q!%^%$!tN%70!v0%!s=0@!s=86}!s=&YQ?~!&?k'@0Q?|!t2&!s%%:BQ1iO2S@1Q4HO2S@2Q:BO2S@3Q2aQ!s4$!s/$1Q4HQ2a!sV%!'kr,O4!#W?$7MO4S@!tU$!saA7;Q2;O4Q4>O4S@5Q7DO!s\I3\!t:'!&Bj&!trBrQ5M!tm+;!sYKK!sY+8!sYJ2@!sY+4!w8%@3!xT,S@6!s/$9S@7Q:3Q4JQ2_g03?YS@8Q4N!&J3$2S@9!t+$!s9+Q!sU$O4S@:O2Q1@Q@9g03@hS@;Q1UQ?]Q?_Q4]Q?`Q?fg03AoQ1|!#B<%3U!ti$NO2Q?ZO5S@<Q!&KD&8Q@:O3dQ4^g03CAS@=Q16!&|y$6f1O1Q1!&H&$6f2O1f1f0!&RY'4ff3!+k'$f!-\3$O3S@>!#M/$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!+$Z%S@?Q@>!sB&4O1!t$$!sB&g03C_!+i&%3f0n20!#K2&12!s-%0i2O2b!#MZ$Oi2P2b!'Ha$P!s+$GS@@Q!uM4@?pB112O!s+$P!s+$GS@Af0Q1<Q1}Q1HQ1|O1S@B!&m^&|!w=%!uM$!sK%!uO$Q1<Q@BO2O3dO4i2Q1!&wZ$QS@Cf4f3!u/&L!+,G,Tg03DCS@D!%og%h!%og-@Eg03ENS@FQ@7O1S@Gf!+~|&T!#O]%!-b+$3FXS@Hg03GfQ:Dg03I4O2S@IQ@!$>`$2[O3S@JQ!&O'&!wP%S@K!&O7%!,+X6!ti$J=S@!&ST,@EQ@7O4!+/B4!,-`2!sA&!+L#$7kQ!u@$KGS@M!u@&NO2O1g03LOS@OQ@E!sc%g03M\S@P!sK&QO3!su$!#Qg$!#Rw%2O!,D]-TQ!vY+i!vY0RQ!vL0!us+!uj+k!uj8Q!ue0R!ue:i!ueCRQ!uX%Q@OQ@R!su'!uF9!+3EIk!tB1S@S!+60>kO!+60E1!+3B+!'~$$@TO3S@UQ!+3FFm!yY%VO!,0B]!x02k!x00W!x0=@VO3S@X!x&@W!x&/@S!wj5W!wj/W!wj;!to0l!to0YQ@Gf1!to5!vA+n!vA%Z!y|BY!y|:!,5`1S@[!u;+1!u;'Y!u;/Y!u;9!ywJo!t=3\!+:A$@]Q!yz9oO3S@^Q!y}D!ygI41!vL%_!yg:S@`!yjH!ws+n!ws0aQ@Gf3!ws51Af6!tG%bQ!tJ4!wp2!s~%o!s~0c!y}0\!wh+4!wh'c!wh/c!wh;!tc47!tc%d!v;&!#7W%e!toF40!to0f!yt94!,9i1S@g!u2+5!u2'f!u2/f!u27!yrI43!t;3h!yr&i!yr943O3S@j!yrl5!v]%k!yr<l!yrH!wj29!s|%m!t3&4!s5%n!wjG3!wj0o!y[0h!wO+8!wO'o!wO/o!wO9!t574!t50p!xy:!,<c1S@q!tP+!&dr&@p!tP/p!tP5!xwJ7!t93r!xw&s!xw:7O3S@t!xwl9f!+Ft=@u!xtH!w,56!w,0v!x<0r!vj+<Q!&i`,47!sZ0w!v}/w!v}7!vh3!,>g1S@x!t7+=Q1H!#dF$@yg03NeS@zQ!s%4!sc&<[g03OmS@{Q4D!#FM&!vJ$8Q2R!u}&3Q=<Q!sH8<!sH,]!sH8!+u&$53!/%a$@|!sV,~!sV?7!sV&}!sV+>P!sV?:!sV&~!sV,q!sV?>!sV%A0!sV+?B!sV?A!sV&1!sV+!w_%SA2!#v|+!x`%!wO2!x`+8!x`/A3Q?h!x`'A3!wS&?z!x`>9!x`2A4!t7+>Q@yQ!xS@!uR69!xND9!xND9Q!x@C9Q!x2C9Q!w|C9Q!wnC9Q!w`4!~B%ef0O1QA2Q@@Q!#O9&21Q@y!#O1%20!#O1121!#O1+yO!#O1$!#O+%A!&vN'B!sP$0!+}-&<!sm$dO3Q@yO3SA!',i$=Q@y!sT$!x73;!x737!x7+@f0!x6T;!x6D;!x6D;!x6D;!x6D;!x6D;!x6D;!x6-SA8!x9+012:f1Q21f0O6!vp5!,wt1SA9!vp+?!x]$!vqR:!vqD:!vqD:!vqD:!vqD:!vqD:!vqD:!vq0:!vq'+045Q1Sg03PjSA;!+g[]!s['2dsQ<W!tP6<!vl&SA<O2SA=f0!$9Uk!$3~@wQ7sQ!%wL'!$+2@Q1iQ3[Q5yQ<!%vs$!+t;4!$'TLSA>Q3[!,><+QO2SA?Q<WO2eSA@Q5WQ4H!vE$H!$,C%<W!+3@'SAA!&hb%!#]J%AB!vN~!vN-!%r_$!+>3I!vN&=0f0!vMdQ3[Q<!&@`$!v?$CQ3UQ1tQA=O2g03R@SADQ4DQA<O2O6OC!/HrN!~H0A=O3SAEQAE!+c5$<Q!{``!#3LA=!#3L,SAF!|0%=9!sP9<!|0%GO2SAH!|0~!|06!%c3'!|0K=S!|0fIQ3[QA?Q=9!xb$J!{{6=9!{{-K!{{2L!vA~!vA-!%]}$!{{RT!{{j=M!{{,M!{{'HO2Q!{v&G!{vXQAFQ=<QAHO3SANQAN!{sk!{vB>!#8V'OO2SAPO3SAQ!#<M8>!#<M,SAR!|I&Z!sP8!#<U$SASO2SAT!|I~!|I7a!|ISt!|IfU!|I'Z!y0$V!|I7Z!|I-W!|I2X!|I~!|I/j!|IVu!|Ikn!|I,Y!|I'T!|I,S!|IZRQ=]QATO3SAZQAZ!|In!|LB?!#9D/[!|F9?!#9?'\O2SA]O3SA^!#Ev8?!#Ev,SA_!|q&{!sP9}!s{%`O2SAa!|q~!|q6!%Eg'!|qK>F!|qfb!|q'{!yX$c!|q7{!|q-d!|q2e!vA~!vA-!%@Y$!|qQ>G!|qj>@!|q,f!|q'a!|q,`!|qZ_Q=~QAaO3SAgQAg!|qq!|tB@!#:B'hO2SAiO3SAj!|z9@!#:B/k!|t9@!#:='lO2SAmO3SAn!#Ou8@!#Ou,SAo!}G%>M!sP9!&-i$ApO2SAq!}G~!}G7T!}GSg!}Gfr!}G&>M!z-$s!}G6>M!}G-t!}G2u!}G~!}G/]!}GVh!}Gka!}G,v!}G'q!}G,p!}GZoQ>PQAqO3SAwQAw!}Gt!}JBA!#;@/x!}D9A!#;@'yO2SAzO3SA{!}J9A!#;@/|!}D9A!#;;'}O2SA~O3SB0!#ZD8A!#ZD,SB1!}o&n!sP8!#ZL$SB!s'$3!}o~!}o7u!}oR?9!}oeB4!}o'nO2eSB5!}o7n!}o,B6!}o1B7!}o~!}o/~!}oU?:!}oj?3!}o+B8!}o&B3!}o+B2!}oYB1Q>qQB3O3SB9QB9!}ow!}rBB!#dxCB!#<5-B:!}i9B!#<5&B;O2SB<O3SB=!}o9B!#<5-B>!}i9B!#<0&B?O2SB@O3SBA!#e88B!#e8,SBB!~<%9E!sP91!s{%CO2SBD!~<~!~<6!'yX,!~<JR!~<fE!~<&9E!z{$F!~<69E!~<-G!~<2H!vA~!vA-!$s{$!~<RS!~<kL!~<,I!~<'D!~<,C!~<ZBQ?BQBDO3SBJQBJ!~<&g03SVSBK!$&mF!/As1SBL!$>S=4!/AvG!$&gIGf!x}$M!$>=YfHQBK!uO>D!$B@9IQ!01g+BN!u`<D!u`/!$1f'IQ2<O2SBO!0/D-BP!sJ3>O2SBQQ2BO3SBR!sD3!0-a'BS!sA3!0-S5BT!sK3HO2SBUQ@!-\9%!sA/MO2SBVQ2PO3SBW!sD3!0,;,BX!w^31AfK!wX%Y!wg&Ff!,RFT!#8i4!#8lAC!te$SBZO2SB[O2SB\O3SB]!#8x8C!#Ci&B^O2SB_O3SB`!#8~8C!#8~'aO2SBbO3SBc!#8~8C!#Co&BdO2SBeO3SBf!#9+8C!#9+'gO2SBhO3SBi!#9+8C!#Cp'jO2SBkO3SBl!#wG8C!#9,'mO2SBnO3SB!&S1$!{<3C!{<:HQ21QBo!$+h'!09{OQBoQB!#P|$O<SBp!{s-QBo!tE$O3SBq!s>$5QBo!--n&SBr!yz0H!|,&s!|,0t!sJ3!|,$u!|,&v!sD3DO2SBw!|0&x!sD3FO2SBy!|34z!sN3!|3${!|3$SB|!sD3!|6$}!|6&~!sD3RO2SC0!|9'C1!|96J!|9$C2!x/&E!|95SC3Q2^Q!03q&QBoO3SC4O2SC5O2SC6O2SC7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2SC>O2f8Q:5QBpQC>f0!s1$qQC=Q:!,}%%QBo!&ok%B[O5Q1T!s=,!&RK$B^O5SC?!s@1Z!s@$aO5SC@!s@1!z]$BdO5SCA!s@0!%bB$BgO5SCB!s@1n!s@$jO5SCC!s=,!%3P$BmO5SCDO2SCEO2SCFO2SCGO2SCHO2g03T0SCI!sX$l!u>+Q9EQBnQ!s>&i!s>,>nQBk!s>'f!s>-MQBh!s>'c!s>,={QBe!s>'`!s>-ZQBb!s>']!s>-9QB_g03UDSCJ!#4g&W!sF,!#|u~!#|u+_Q5!$$EO1@!s]$~Q<~!zD$!#CX_C!'qhMQ<iQ<j!'Bf/2JO3SCL!tEU!'idN<lQ<m!'@T/!tE%N!tESQ3[Q<!',I%COeSCPO8QCMQC!%4AN=GQ=HQ!ujWQ!#GT2AK!%:,%012GSC!%rLN=JQ=KQ!uyY=!%\2$SCSeSCT!#Ex&_O2SCU!#E{&^O2SCVO6SCW!u+0!+BE$<rQ=9O2SCX!u=&<W!#>U'GSCY!|Hl!+H4V!$-V$!$$t,!#~-D!}4+!}6G!uy%=0Q=S!%x?%TQ<~!uv%!#J[`4tQ!vp%=M!vp&eSCZQCUQCVO6O=!zjUhQ=i!zjX[!zj4W!zj0\!tTOkQ=l!zj[!%Kl$SC]eSC^!zj'bO2SC_!zj'aO2SC`O6SCa!zj:ZO2SC!#rB$W!zj2c!zj~!zjLa!zjIj!zj^!+ND%=u!zjnb!wh&!zj+dQC_QC`!zjX>:Q>;!zjXe!zj4d!zj0f!tTO=Q>>!zjZ>!-I:$SCgeSCh!zj'eO2SCi!zj'dO2SCjO6SCk!zj:{O2SCl!u=&!zj1m!zj~!zjK!#}6,!#zHD!zjY>F!%Yb%G!zjnl!wh&!zj+nQCiQCj!zjY[Q>\!zjXo!zj4t!zj0p!tTO^Q>_!zj[a!zj&qeSCr!zj'hO2SCs!zj'gO2SCtO6SCu!zj9>MO2SCv!u=&!zj1w!zj~!zjLT!zjI]!zj^g!zj&h!zjnv!wh&!zj+xQCsQCt!zjY|Q>}!zjXy!zj3B6!zj0z!tTN?0Q?1!zjZ?3!zj&{eSC|!zj'kO2SC}!zj'jO2SC~O6SD0!zj:nO2SD1!u=&!zj0D2!zj~!zjLu!zjI~!zj]?!'0F%?:!zjm!vp%?3!zj+D3QC}QC~!zjX;wQ;y!zjWD4!zj4G!zj/D5!zjOIQ?J!zj[L!zj%D6eSD7!zj'!z:$8!zj'mO2SD9O6SD:!zj99EO2SD;!u=&!zj1<!zj~!zjK!+n\I!#q<$!zjZR!zj&S!zjn;!wh&!zj+=QD8QD9!zj$:5QC?QCH!#[n&l!#_7'!#]62!s>+!#]61!s>,!#]60!s>+!#]61!s>,!#]6$JQB]!'&Y&!s>$!xXk!#Jt@@Q5!$U'O!#\n$=SQ=S!#\ndD>QCQQCTO8!s-%QC[Q!#O,7=M!#O,$D?Q!#O,$=9!{}/@!{}~!{}E!#VD$!#O,O!w7+!{}NT!#O,-=S!{}k!vp$=n!vp&eSDA!#O,-!w\%eQ!#Kw7=M!#Kw$DB!w\$d!w\2C!w\~!w\K!#KwO!w\Y!#Kw,!w\m!vp$>@!w\,D!#Kw-!w\%oQ!#Hi7=M!#Hi$D!$'5$t!w\2F!w\~!w\L!#HiN!w\Z!#Hi+!w\m!vp$>a!w\,G!#Hi-!w\%yQ!#E[7=M!#E[%!#Gr&!w\1I!w\~!w\L!#E[N!w\Y!#E[,!w\m!vp$?3!w\,J!#E[-!w\$D4Q!#BM7=M!#BM%K!w\$G!w\2L!w\~!w\K!#BMO!w\Z!#BM+!w\m!vp$?L!w\,M!#BM1@QCG!#BM,!#zD%!#BM3!s>'!#BM2!s>+!#BM1!s>'!#BM%JQB`!',K&!s>$!#B5~!#B5+aQ5!$foO!#B5%tQ=t!#B5eNQC[QC^O8!s-%!#=W<n!#=W%OQ!#=W%Z!{e/P!{e~!{eFj!#=WTa!{eUu!#=W/t!{ek!vp$>@!vp&eSDQ!#=W-!w\%!#=W:n!#=W%RQ!#=W%!w\0S!w\~!w\L!#=WO!w\Y!#=W,!w\l!vp$>a!w\,T!#=W-!w\%!#=W:n!#=W%UQ!#=W%!w\0V!w\~!w\L!#=WO!w\X!#=W-!w\l!vp$?3!w\,W!#=W-!w\$!#=W;n!#=W%XQ!#=W%!w\0Y!w\~!w\K!#=WP!w\Y!#=W,!w\l!vp$?L!w\,Z!#=W1AQCF!#=W,!$8[%!#=W3!s>'!#=W2!s>+!#=W$JQBc!''G&!s>$!#=?~!#=?'>3Q5!$s=O!#=?$>FQ>F!#=?e[QCeQChO8!s-%!#8a;>@!#8a%\!#8a&{!{M/]!{M~!{ME!#<j$!#8aO!w7+!{MM>G!#8a->F!{Mk\!#8a&{!{M&^!#8a-!w\%!#8a9>@!#8a%_!#8a&!w\0`!w\~!w\L!#8aN!w\Y!#8a,!w\m_!#8a&!w\'a!#8a-!w\$!#8a:>@!#8a%b!#8a&!w\0c!w\~!w\K!#8aO!w\Z!#8a+!w\mb!#8a&!w\'d!#8a1BQCE!#8a+!$I|&!#8a2!s>+!#8a%JQBf!&|M&!s>$!#8I~!#8I+TQ5!$z?O!#8I%gQ>g!#8IeeQCoQCrO8!s-%!#3k<a!#3k%f!#3k%>M!{5/g!{5~!{5F]!#3kTT!{5Uh!#3k/g!{5kf!#3k%!vp%eSDh!#3k-!w\$!#3k;a!#3k%i!#3k%!w\1j!w\~!w\K!#3kP!w\Y!#3k,!w\l!$jn$L!w\,k!#3k1CQCD!#3k,!$VO%!#3k&JQBi!&p]&!s>$!#3S~!#3S+uQ5!${{O!#3S$?9Q?9!#3SelQCyQC|O8!s-%!zu<?3!zu&m!zu'n!zu/n!zu~!zuF~!zuUu!zuT?:!zu/?9!zukm!zu'n!zu&o!zu-CJQBl!&cg&DQBm!zT~!zT-9nQ5!$x;O!zT&RQ?R!zTfp!zF$7!&aN$!s$'QBqeQ:5QBrQC<g03VfSDqQBl!$gP$!}|&DqQBi!s8&!#>c$DqQBf!s8'MQBh!s8$c!s8&!#fk$DqQB`!s8'ZQBb!s8$]!s8'9QB_QDq!$`9%!s;%<WQB\fg!|901=Q1TQ!+LM13Tf1O!%cb%Q!1fJ&!v@$3!|L'rQ1=Q!+Li$ff1Q!+BO2!$2,&\O2SD!$A]'[O2SDtO6QCM!tS03[QAA!$43/uQCPQDsQDtO6SDvO9!u'6!+3=1!u'/SDw!1hl'!$pxAF!%&f'SDxf1O4!1i:%!uk5Q1=Q=Ng03X;SDy!sq6E!$jB$DzO2SD{O2SD|!tH+f1!vI+UO2!/BT%!vK'!$W]%QCQQCW!ub9!'u\0!ub1}!ub/!ue0DxO3SD~!$s<8F!%,6'SE0!upEoQ!uk;!$t&$E1O2SE2!tN1|O3SE3Q=<f1QDyQ!v/9vO2O5!v13!$&u$!$/K$!v18!'`J1!v10E4!v12Q!u{%E0O3SE5!$uq8F!%:\'SE6!v-D>A!v-;!$v_%E7O2SE8Q@zQ!ux$QE2O3SE9Q=]!v'%E2Q!v9C>H!v9%!v;3!#j{$!#oQ$!v;9!'KB0!v;1:!v;3!v0%E6O3SE;!$x[8F!%2['SE<!v;Eb!v;<!$yI$E=O2SE>!tK$9!tK$8O3SE?Q=~!v;&8Q!vIRi!vI'!vK3!#X/$!#\]$!vK8!'6J1!vK1@!vK4!v@$E<O3SEA!${U8F!%@F'SEB!vKD?4!vK<!$|C$ECO2SED!tK$?!tK$>O3SEEQ>P!v=&>Q!vY_?;!vY,!v[3!#JA$!#No$!v[9!&}[0!v[1F!v[4!vP$EBO3SEG!$~_8F!%8e'SEH!v[EM!v[;!%#M%EIO2SEJ!tK$E!tK$DO3SEKQ>q!v?&DQ!vinT!vi/!vk2!#AY%!#F/$O9Q:5QBtQC;g03YISELQ1=QBs!&-Y/C!&-Y-EMg03YgSENQ?w!#7c&1!%#;'fDQ2<O1SEOQ4J!wd$!%#T&2SEPO6QBtQ!/tx+1SO!/tw1!%$%&!t|$:QEPQBOf0O6SEQi2R1!#@~$R!u+$vQC:Q!u#&u!u#&EMQ!tg&>!tg&2BfDQ2>O1SER!ta&2BO2SESO6QBv!t[&2B!tU/2B!tO,SQBQ!tO%T!tJ-xQC9!u>'!%+U%!%2Z$!uB-J!sk'SEUp+04AQBwf@Q2DQ4J!&TL$Q2DQ2Z!y~'VO6!t&$zQC8!t&3F!t&2!%&A/!t4'Wp+04@QByf@Q2F!t4-F!t4-X!t4&|QC7!v\'{!v\4!/[$$1Q@TfDQ2HO1SEY!v\&@TO2SEZO6QB|!tu&@T!tk/@T!v\,ZQBUf0O6!vY-~QC6!tG'}!tG4M!yf+Q?pO1SE[fDQ2MO1SE!/n|$=QE[O2SE]!/q''B}QE[O3SE^!t]&E[!x;0P!t]+!&2D,E[Q2P!&ZO&!,G5$1!s%~!s%q3e!,{\0!s$~!s$1!&5c0E[!&5c'2PO!&5c-QBV!|B%_!xg,C1QC5!wh&BZ!wh-!%1C%!{+'`p+04>QC0f@Q2R!{+-R!{+-a!{+%C3QC4!%1v$fBf1g03[1f1Q2ZQ2ZQ4^f0O5O2i2S2Hr!t,$S!s+$0SEbg03\BSEc!%1{,l!#Ly%!s;0i!#L|%!s;0f!#M#%!s;0c!#M&%!s;0`!#M,%!s;0]!#M0%!s;-!#7l&WQB\g03]V!s@+O2SEdQCMQDvg03^hSEe!0'p$Q2b!#M=$QDsO1Q!&,j%A!&,]%Ef!#LK55X!#LK'E!#fr~!#fr,!&,L%x!#RoK3[Q=0Q5z!#Uzd!$Z;$5X!v,$h!#O/&O7O9!#LR$Q!vh/=9Q3TQCUO1Q!&$J$2A!&$J%Ei!vh4K!vh0!#^/~!#^/,!&$9%!vhQT!vhk=M!vh'k!%$o'!vh$[QCa!vh1Z!vh$_O1Q!%zi$2A!%zi%El!vh4W!vh0!#ZC~!#ZC,!%zX%!vhQu!vhln!vh'n!$Tf'!vh$eQCk!vh1{!vh$iO1Q!%t`$2A!%t`%E!$tF4d!vh0p!#e[~!#e[,<!vhU>G!vhk>@!vh'q!$=A'!vh$oQCu!vh0>M!vh$sO1Q!%n%$2A!%n%%Er!vh4t!vh0s!vh~!vh/]!vhVh!vhla!vh't!$&j'!vh$yQD0!vh1n!vh$}O1Q!%fz$2A!%fz%Eu!vh3B6!vh0v!vh~!vh/~!vhU?:!vhk?3!vh'w!#u1'7O9!#m6%!vh/9EQ3TQD8O1Q!%_N$2A!%_N%Ex!vh4G!vh0y!vh~!vh-!%_=%!vhQS!vhlL!vh'z!#lF'7O9!'I`8!s$%i2T4HDT!'XJ$Ti2U3HD!#Nt$U!s9%!s2Ai2V3Hms!s3$V!s+$Qi2W4__rc!s4$W!u`$Vi2X4Hinv!s4$X!,2v$n211100001012!s/$0!&[>$Qi2Y3Hf!#EU$Y!sSEZ2H!2\x$Z!sRC!s+$!0k#%n20!sL-123000i2[1e!u-$[i2\4Hsok!s4$\i2]3Hfb!s3$]i2^3Hv!s3%^i2_5Hpin!uy%_i2`4Hsc!x+%`i2a4Hsc!v{%ai2b2C!x@%b!0'f+f0O6i2c1!/\g$cf0O1Q6DQ4tQ6>Q6!13r9!0-d-!0-SF2JQ!0,XFf0Q6>Q!-x9%!/:3$!&u@Ge!%Y}122O3SE{Q!%b&73eO3SE|!u'E!00FIg!&hP>E}!ulE!s-$!00F46If8Q6=!00#:=O5!-[s&!&i5,:<O3SE~Q!0'3+!-VS&!-Ve'!-Vw+!-W1'!-WC'!-WU'!-Wg'!-Wy'!-X3'!-XE'!-XW'!/~j:=O1SF0O4SF!-X1'UQ2[Q7FQ!/~]$;dO1SF2O4SF3Q7SO3SF4O3SF5O3SF6O3SF7O3SF8O3SF9O3SF:O3SF;O3SF<O3SF=O3SF>O3SF?O3SF@O3SFA!#6gM!/=N%!/1r+XO!/=S]:=Q!-W%%!,U0'FB!-^?4:<!/yA/E~Q6xQF@f!&t6$i!sj'wO2QFB!/%o2:<!/yA/E~Q71QF?!ujO|Q!/q<5=O!-,BT!#~i$3SQ:=!/q<-:<!,n5$F!,+5$SF!,Hd%3SQFC!,V-$FE!s]&!/q<8:<!/q</E~Q75QF>Q!/q7H!#3G&!/lp,<Q8?Q8CQ!/mY58GQ8KQ!/f7O!/S;7!tM+!yYU!/G$\7kQ:~!'Yn$FF!/`?-!-hT8:~!/`''pB!-hT6:<!/_}/E~Q76QF=!v:O!/SF&!-9_-!-47V!-gu-:<!/]U$!|\:!/]U-E~Q79QF<!/]UI=!yB'!/Z_+xQ8yQ!/[h88}Q90Q!/YWmW!yB~!yB3FF!/YWD:~!/YWA:<!/YW/E~Q7:QF;!y7W!-:H-U!y7f8!y7>:!u%1<QF:!/YW=!/}X%p,1SQ92Q93Q!/W|296Q98Q!/VC[9=Q!/S:-h!xt~!xt7M!xtF;O2SFG!xwA<!vt1=QF9!#<jT!w8$YO!/S:`:<!u$&H!xq<=!t{1?QF8fK!sh1>!#<`:!/S:-E~Q7AQF7!y:/!%'tN9IQ!/N-0>!{bV!/N-9FH!,rZ$!#<`&!#<U$FH!/N-9:<!/N-/E~Q7BQF6!uP/!/M+I!/bq%!s@,9MQ9NQ!/KB79QQ9SQ!/IE[9WQ!/Fy3TO!/Fy~!/Fy>FG!/FyAFF!|RAB!wF1CQF5!/Fy+:=Q:=!zN7C!s\0F1QF4!/Fy6=Q6=!/Fy+!01I+!#Jt$!//4m6=O2SFIQ5sQFI!#VyA!tQ+Q6=!/Fy1=Q!/F['=!/F[3!t1$JQ3o!sN'SFK!';+$!s<,aO2SFLO2Q8LQFJQFK!s+$LQ8M!s/$J!//4%FJO2!/FEC=Q6=!#yc%6=!/FE'!/Cl%9dQ9eQ9fQ!/BX~!vj/!sS?FIQ4YQ!/BEI!vK,!/B2/!s+$!//4/!#9GJG!+#3%!/Av=:~QF0!#?=AF!#Ig0F3!/Avc!+M>$!/AvG;d!/Av6:<QF2!/Av$:<!/Av7:<QF3!}x1!/AvQ9pQ!/;[+!#4vT!#NC,FB!,~p$!#8K1B!/;[9:<!/;[/E~!/;[A8Q!/54N:~!/54N:~!/54A:<!/54/E~!/54-!/3B1:<!/3B$!#>G:PO4eQ!/3=$E~!/3=H!//~/:!0Yq'tQFAO3O4SFMeQFMQ!/334:~!/33FF!sJ'F1Q!/1L/FN!/1L3:~QFNO4SFOeQFOQ!/1G1e!&6m$FP!/1G7e!&6m$FQ!&6m2FR!sQ6>O2SFS!/1G$FT!-LL$FU!/1G$cQ:5QFRQFUp+03b!s4$TQ5gf9!/1G5FP!$2P%;D!#Qa%VO!/0f/!t_$!sG&!/1+4FS!sD-!/0r3FWeQFWeQ:AQ;D!u0%:DO3SFXeQFXQ:5Q:IQ!/&7-!-9BNQ:bQ:eQ!-6~W!-{}]Q:hQ:k!+X4~nQ:nQ:qQ!-JDW!-u+tOO!-c/~:sQ!-qu5!tBV!-qufQ!-HN~Q:vQ:xQ!-F,W!-oN]!-hL+!#[;-YO!-hL~!-hL'o!tAa!-k>vXO!-k>~!-k>7XO!-k>pQ:}Q;G!-j~$FYO2Q3oQFY!-i[9;G!-j~$FZ!sO&Z!sO>pO2SF[!sO&[!-j~9;G!-j~$F\!sO&\!sx=73O2SF]!sO&]Q!-j~8;G!-j~$F^!sO&^Q!-j~8F_eQF_eQ;7Q;GQ;@O2SF`eQF`Q;BQ!-h['g!$M5-Fa!-h[$FbeQFbQ:5!-aw/@EQ;IO4SF!-bz3@EQ;KO4SFd!s@7MO4SFe!s@7OO4SFf!s@7!t\$g!s@7WO4SFh!s@7[O4SFi!s@7^O4SFj!s@7bO4SFk!s@7fO4SFl!s@7iO4SFm!#?-%!yn$!yJ$!x~$!xZ$rO2SFsO2SFtO2SFuO2SFv!-dT$;tQ!-d>N!%tS$!-b+0oO3SFw!|3SSF!-1{N;}Q!-_r2!tE$y!}RW!+c$,7kQ@E!#pc%z!#pc%{O2SF|!#Ir&z!-_r,F}O!-Ig$@E!-_m/<!-'}0@EQ!-_L&!s1%!+M}3F!+zS$FdQFvQ:5Q<:Q!-_$NQ<<Q!-\t6WO3SF~!v1S!tFO?Q!-Zh6WO3SG0!wQirO2SG!0h{$!#u3'G1!-Ze3@E!-Ze/!-ZW1@EQ!-ZI&!s1%!wH5d!wH%eQFu!#_},!-Z&j!/:4USG!&&hN<IQ!-Wv1kO3SG!#:JV!-Wv?@E!#f~$G4!#cq%!wY'4!-Ws3@E!-Ws/!-We1@EQ!-WW&!s1%!wY5e!wY%fQFtQ!-TF4@E!#~<,G5!#T'%!t]'5!-TC3@E!-TC/!-T51@EQ!-T#&!s1%!t]5f!t]%gQFs!}Z$XQ!-RwO<aQ!-Oh/oO2SG6!wfSQ!-Oh'<!,pO0!-NKQ!&V}$Q!#7NT!t1OlQ<mQ!#7:T!+g0%!$yq$K!$yq5!+sd8Fz!-:M$G7O2QF}!#@$$!-=B:G7O1Q!-=,=@E!-=,/=!#7x3!-<i&!s1%!yD5!+s0$FhQFrQ:5Q=:Q!-;^O=BQ=EQ!y6Y!-8<$!-6|`!&Z8%!y6~!&Ym&!y6\!-2W$K!$|^%!y6H;UO2SG!/v}%G7!~}&Q!-'8=G8O1Q!-'$=@E!-'$/!-&r1@EQ!-&d&!s1%!y>5h!y>%iQFq!x&$[Q!-%YO=cQ=f!y>[\Q=^Q!,|w`!&Xd%!y>~!&XA&!y>]o!y>+v!y>KYO2SG!%BB%G8!y>/!,q39G9O1Q!,p{=@E!,p{/!,pm1@EQ!,p_&!s1%!y>5i!y>%jQFp!x&$|Q!,oTO>5Q>8!y>[}Q>0Q!,jr`!&W8%!y>~!&Vm&!y>\!,fM$K!%&r%!y>H9iO2SG:!y>&9!y>/!,_-9G:O1Q!,^v=@E!,^v/!,^h1@EQ!,^Z&!s1%!y>5j!y>%kQFoQ:5Q>NQ!,]OO>VQ>Y!y>Z!,Z,$!,Xm`!&Ud%!y>~!&UA&!y>]b!y>+i!#3VJ`O2SG;!y>&:!y>-!,M%:G;O1Q!,Lq=@E!,Lq/!,Lc1@EQ!,LU&!s1%!y>5k!y>%lQFn!x&$oQ!,KJO>wQ>z!y>[pQ>rQ!,Fh`!&T8%!y>~!&Sm&!y>\!,BC$K!%0L%!y>IdO2SG!,:|%G;!y>/!,:|9G<O1Q!,:l=@E!,:l/!,:^1@EQ!,:P&!s1%!y>5l!y>%m!#f5%?@Q!,9XO?EQ?F!y>Z!,7:$!,5z7!#[sO!&Q9$!x6]M!x6+!,'h>!#[i$G!,'hFF{O1Q!,'X=@E!,'X/!,'J1@EQ!,'<&!s1%!w{5m!,'<<Q!,'7-@EQ?ZO4SG=eQG=Q!,%V+!+bf%!,#m0!,#b0!,#W0!,#L0!,#A6F0O2Q!+~t/G>!+~t/i!+~t=Q?gQ!+~g9!+~Z4!+~R'!+~J'!+~B'!+~:'!+~24!+~&=!+}k'F0Q!+zIAG?Q!+x3$?{Q?}Q!+k_'@3Q!+jd4@5QF0O4Q!+gq'G@QFNQ4JQ!+g\3!s@$O4SGA!%+U$@9Q!+gW4G>Q!+g9/GA!+g9$Q!+cJ<!+Sz+j!#k/-GBQ@FQG@O1SGC!+c@7Q@HQ@IQGC!{S$2[O3SGD!$#/%!+`7'!3Cx6!+L[1GBQG@!+LH53j!'<_9!+[K&GBQ@M!tq&E!+Bl&GB!{@'P!sA&FO!+bgH@WQ!u`0GDQ!+]<C!u/-!+]<8!tg,!+]<'!t_:!$dmIm!'JS1GG!+b$>mO!'JSE!wy%!+b$%=O1SGHO3SGIQ!$e$Fof1O2SGJO!'JiX!+b$6m!zF0K!w\4!yy+GJO3SGL!ys@K!wj/GG!y[5K!wj-GK!wj;!to&@aQGC!+am,!t\+!'Mq'0!{WE@a!{W:n!{W:!+ag'a!yf/a!tz9!y^I41!y^3M!'Q3>1!y^G!yHI4!4Pv$GN!yH_@DQ@fQGC!+aK,!y/,bQ!t'4!+YV71!y~0O!y?0M!wC+!+aB&GO!y?/O!wC;!tZ2dQ!+\AH2!tZ0P!y7942!y7:!+a&&GP!tr/P!tr7!y5J5!y53Q!y5?5!y5n7!'RYU!y20!wF0!+`m&!+gM$GR!wRG5!wR0S!y-0Q!w:+!+`m&GS!w:/S!w:9!~_2v!xN:6!xN:!+`W'v!~_/v!t:5!xL?A4!x1?9!x1n;!x1c!vK/A3!vK/!+Y,,!+_x09!w{0T!wZ/T!vF7!st%!+Px+=Q@yQ!+Mw'SGU!+[_1!sQ0!tG/:!tG0V!+[_,GV!tG&!+[_4!+V3,>!tG$!+S3+1!+XF'GUQA5Q!+W6B=!}`3W!t%+!+W65AN!%c^8=!+RNC=!+RNC=!+RNC=!+RNC=!+RN-GX!v4+!+VAA!2yy1SGY!u{+!+VA9AE!%ig8<!+UqC<!vID<!vID<!vID<!vID<!vI0Z!vI'!+kn$SQ!+UlnAPf0Q!+RX-ABQ!+ON+P!+$r+O!'jkUAQQAQ!'ushA[!u%%=9QA]f0Q!+K^-ALQ!+HT+]!u%,\!u%W^QA^!u%jk!u%&ZQAmf0Q!+D>-AXQ!+A4+m!u%,l!u%WnQAn!u%j|!u%&{QA~f0Q!+<N-AeQ!+9D+~!u%,}!u%VB0QB0!u%iB>!u%%>MQB@f0Q!+40-AuQ!+0~'B@!'rw+?!u%WAQBA!u%ji!u%&nQBkf0Q!+'B-B7QB8!%@N'!tqRlQBl!tqi!#6T3!#7%%!%|27D!+#rCD!#6yCD!#6yCD!+#f-G[!#6|8D!%pC&G\O2SG]O3SG^!#7,8D!+#f-G!+H6%!+#f7D!'m_&G`O2SGaf0Q!'}#-BHQ!'yu'G!+BE+G!+BEYG_Q?BQGaO3SGbQGb!x?'!'ypHG!#;u2c!#DI>G!#DImI!#HV$d!#DLY!'ypB!3^P2!'y\=!3^P/!'y>$!'x~$!'xi$!'xJ-BUQGH!sU%!'x$$!'wi4!'w`'H!'w`\EKQ>qQEJO3SGe!#>28E!y{+fO2SGgO3SGhQ!'t\'BL!#A,'HQ21QGh!#EM'!'tDPGhQGh!yj&SGi!v[-QGh!tW$O3SG!,1Y$5QGh!'tD'Gk!v>$t!s+$!wj$!'sN$!'s+-B{!vm$SGl!s@$~Q1TQ!'rH4C2Q!+$/2SGm!'r6/GhO3SGnO2SGoO2SGpO2SGqO2SGrO2SGsO2SGtO2SGuO2SGvO2SGwO2SGx!'r6&GiQGx!'r6$GjQGwQ!'r6'Gh!$;V%D{!'r6-Gh!$5]%E1O5SGy!s@1Z!s@$7O5SGz!s@1!x7$E=O5SG{!s@0!#{c$ECO5SG|!s@1n!s@$IO5SG}!s=,!#od$GfO5SG~O2SH0O2SH1O2SH2O2SH3O2!&CQ%Ge!u9+Q9EQGg!s>&EK!s>,>nQEJ!s>'E!s>-MQE!&DA&E?!s>,={QE>!s>'9!s>-ZQE8!s>'3!s>-9QE2Q!'r+4D{Q!'oQbLO3SH4!#r0RSH!'EQN!'oQ5!tE$!#t{TCOeSH7O8QH5QH!+AKN!$<4$!u_W8!#9s+!'o2U!uZWSeSH9!#;&%E!zL$:!#;,%E!z_$;O6SH<!te-YQCZQH:QH;O6O=!v:UhQ=i!v:X=!tS-!'jZT!v:W]eSH>!v:'8O2SH?!v:'7O2SH@O6SHA!te-cQCdQH?QH@!v:X!$6+$!v:WB!tS-!'f&T!v:WgeSH!#P\&E>O2SHD!v:'=O2SHEO6SH!#B&,CmQCnQHDQHE!v:Y[Q>\!v:XG!tS-!'aRT!v:WqeSHH!v:'DO2SHI!v:'CO2SHJO6SHK!te-wQCxQHIQHJ!v:Y|Q>}!v:XL!tS-!'\zT!v:W{eSH!#U%&EJO2SHN!v:'IO2SHOO6SHP!te,D2QD3QHNQHO!v:X!'X^$!v:W!+#R,!'XJU!v:VD6eSHR!#K6&gO2SHS!#K9&fO2SHTO6SHU!te-<QD=QHSQHT!&[^&GyQH3!#?3+!#A/&!#?32!s>+!#?31!s>,!#?30!s>+!#?31!s>,!#?3$JQE3!'T-+E1QD>QH8QH9O8!s-%QH=Q!#61-D@QDA!#61-!sK%BQ!#3B-DCQDD!#3B-!sK%GQ!|S/DFQDG!|S/!sK%LQ!yd0IQDJ!yd/!sK%QQ!vu0LQDM!vu2zQH!#C&,!#Dd&!vu4!s>'!vu3!s>+!vu2!s>'!vu&J!vr$Z!s>,DN!vO$>O8!s-%!v84PQDQ!v8/!sK%!v82SQDT!v8/!sK%!v82VQDW!v8/!sK%!v82YQDZ!v82{QH1!v8-!#G\%!v84!s>'!v83!s>+!v8%J!v5${!s>,D[!uj$CO8!s-%!uS4]QD^!uS/!sK%!uS2`QDa!uS/!sK%!uS2cQDd!uS2|QH0!uS,!#Io&!uS3!s>+!uS&JQEE!&r%+ECQDe!u,$HO8!s-%!tn4gQDh!tn/!sK%!tn2jQDk!tn2}QG~!tn-!#KE%!tn'J!tk$n!s>,Dl!tH$MO8!s-%!t14nQDo!t1-CJQGe!&`@+GfQDp!sZ$R!&]e1G!$KG$GkQGvQDqQGe!&]`+GgQDqQEK!&]`+EJ!s8$E!&]`+ED!s8$?!&]`+E>!s8$9!&]`+E8!s8$3!&]`+E2!&]`5D|f!&2|,!&\~-h!&\~<D|O2SHV!#6l%D{O2SHWO6QH!#`O,DuQH7QHVQHWO6SHX!&Ld4!&\KLH!&\K+HY!&\KE!&L:8G!&\F$HZO2SH[O2SH\!tC+!&KA$h!&\F8!#I5%QH8QH<!u>6!&\#<HYO3SH!+P=9H!&\#+H^!&\#[G!&\#&H_O2SH`!tN1\O3SHa!&N''!uh9!&\#6!#9Z%!#9w$!uj5!&[`4!u\%H^O3SHb!#cb8H!&[`+Hc!&[`[G!&[`&HdO2SHe!tK$a!tK$`O3SHf!&Pw'H`Q!urC!&[`9!#8q%!#96$!ut6!&[A3!ui%HcO3SHg!#f68H!&[A+Hh!&[A[G!&[A&HiO2SHj!tK$f!tK$eO3SHk!&S{'HeQ!v&R!&[A:!#8}%!#9B$!v+6!&Zz3!uy%HhO3SHl!#ho8H!&Zz+Hm!&Zz[G!#i]&HnO2SHo!tK$k!tK$jO3SHp!&W7'HjQ!v:_!&Zz=!#9~%!#:C$!v<6!&Z[3!v1%Hm!#{^:H!#kW'!&ZU[G!&ZU&HqO2SHr!tE$p!tE$oO3SHs!&ZU'HoQ!vDn!&ZU>!#;n%!#<3$!&ZU'GuQ!&ZP7E!$,J-HtQENQG?!&ZK4QEOQ!&Z3&EQpB!&YQ,Gt!&YQ2!sm,!&YQ+QERQ!&Y?&!&Xn1GsQ!&Wj-E!&Xn$!&XX$CQBwQ!&X>,Gr!sR3FO2Q!&Wv$BQByQ!&W\&GlQGq!&W\2!tg,!&W\&GHQ!&WU'GHO2SHuO6QGl!t4&G!&am$@!&Uv$GH!$+n&QHu!&WU6Gp!&WU2!t@,!&WU&E[QE\QE]O6QE^Q!&RU1Go!tG&DzQ!&R=$@QC0Q!&Q{&GmQGnQE!&P30!#AA$Gg!s;0!#B@$EJ!s;1E!#@c%!s;0?!#@f%!s;0!#@i&!s;03!#@l%!&QD7D|QEdQH5QHXQ!&Q/4HVO1Q!&Px-EgQEh!#@E&O7O9!#>4$!&N$5H:O1Q!&Mq-EjQEk!#`z'!sa$=QHA!&Jy5H?O1Q!&Jj-EmQEn!#O>'!sa$BQHF!&Gr5HDO1Q!&Gc-EpQEq!#LB'!sa$GQHK!&Dk5HIO1Q!&D\-EsQEt!#J''!sa$LQHP!&Ad5HNO1Q!&AU-EvQEw!#HQ'!sa$QQHU!&>]5H!}\$!&>N,EyQEz!#G\'!&;VA!zD$!&;GM!s+$!&;@%!s+$!&;8%!s+$X!&:/GY!sLH!&:{c!tl$[!s+$\!s+$]!s+$^!s+$!}4%`!s+$a!s+$!&:A1!t+$!&:<%CQ4tQ6@Q6!4DK9!&8H-!&87F2JQ!&7NFf0Q6@Q!%kT%?Q!&:<Kg!&:<5Q!#z_73g!#},F!&:6Ii!$BP_!s-$4SHv!&:66:Q6?!&:6:?!&:67;DO3SHw!&:6~!&:6L?O1SHxO4SHy!t\'!&:601CQ5RO1SHzO1SH{O4SH|!&:>$H}O3SH~O3SI0O3SI1O3SI2O3SI3O3SI4O3SI5O3SI6O3SI7O3SI8O3SI9O3SI:O3SI!%B`N!&:>3ZO!%|W]FVQ!%`T%!%;$'I<!%e;4;D!&:>$SI=!x7&HwQ6xQI:fL!sp&!sm&wO2QI<!%u72;D!&:A$SI>!sf,71QI!&#DO!&:D7?O!&:D]FV!&:D-;D!%H_$I?!%H_$I@!%=}'I?!&:D$IA!s]&!&:D8;D!&:D$SIB!u^-5QI8!&:GI!#3R&!&:G~!&:G=!ybU!&-5\<B!&:<D;G!&:<A;D!&:<$SIC!w7-6QI!#l^N!&:?7!%[8V!%nr-;D!&:?$!|]:76!u+$D!u+-9QI6!&:BI?Q!&:B~!&:BCY!y=~!y=6!&:BC;G!&:BA;D!&:B$SIE!w7-:QI5!y=W!%aO-W!y=f8!y=>:!u+$F!u+-<QI4!&:H=!&Fi%p!&:H~!&:H-j!xz~!xz0<C!xr=<L!xjA<!vd$G!vd-=QI3!#<dT!w$$[O!&:8`;D!%R8$IH!xd<=!t~$I!t~-?QI2fM!sk1>!#<Z:7?!sf$J!sf-AQI1Q!&:>j@O!&:>kI!&:>%!#<Z&!#<O$I!&:>:;D!&:>$SIK!uS-BQI0Q!&:AT!3B5&!&:A~!&:A=VO!&:A~!&:A;<M!|V>B!|VAB!wA$L!wA-CQH~!&:<+FVQFV!zO7C!s_$M!s_,HyQH}!&:?6?Q6?!&:?+!#Mi$!&8l$?!&:?q?O2SINQ5sQIN!&:?I?Q6?!&:?1?!&:?+?!&:?3!t1$OQ3o!sN'SI!0[b%!s<,aO2SIQ!&:?$IOQIP!s+$QQ8M!s/$O!&:?%IOO2!&:?C?Q6?!&:?&?!&:?~!&:?<!vj-!sS?IN!&:?M!vK,!&:?h<L!&:?3SIR!#?=6Hx!#?=AHy!&42+HwQH|!&:Bc!z\%Hz!2Q;$!&:JGHz!&:J6;DQH{!&:J$;DQ7GO2SIS!u97|!u90!&:M_!3_-V!#8Z+<!%dz$!#8Z1<!&:M9;D!&:M/Hw!&:MA:!&:MI<TO!#ECBM!#ECBN!tf1!&:8;;D!&:8$!#>G:!&:8,Hw!&:8&SIT!&:;M;D!#Ww&tQI;O3O4SIUeQIU!&:;5;GO3SIV!#Xr&!&:><H|!s/'y!&:>0IW!&:>3;GQIWO4SIXeQIXQ!&:>1g!&:>$IY!&:>7g!&:>$IZ!&:>2I[!sQ6>O2SI\!&:>$I]!%z6$I^!&:>$eQ:5QI[QI^p+03d!s4$]Q5gf;!&:>5IY!#m9%FaQ6rO!&9u1!t\$!sD&!&:;4I\!sD-!&:;3I_eQI_eQ:AQFa!u,%:DO3SI`eSIaQI!2FH$!&:>0!%qVO!&:>$G!&/\Z!&:>`!%M<~!&:>%!%|hW!&:>tQO!&:>~!&:>8!tBV!&:>g!%}p~!&:>%!%}[W!&:>s[O!&:>~!&:>7[O!&:>~!&:>KZO!&:>~!&:>7ZO!&:>t@E!&:>$Ib!&7y$Ib!&8s9@E!&:>$Ic!sO&c!sO>pO2SId!sO&d!&:>9@E!&:>$Ie!sO&e!sx=73O2SI!4Pw%If!&:>9@E!&:>$I!4qc%Ig!&:>9IheQIheQ;7Q@E!&:>$IieSIjQIi!&:A%@R!&:-$IkeSIlQIkQ!&:11GB!&:1$ImQ!&7O1GB!&:1$In!s@7MO4SIo!s@7OO4SIp!s@7RO4SIq!s@7WO4SIr!s@7[O4SIs!s@7^O4SIt!s@7bO4SIu!s@7fO4SIv!s@7iO4SIw!#>y%xO2SIyO2SIzO2SI{O2SI|O2SI}O2SI~O2SJ0O2SJ1!&:1j21O3SJ!#GiSSJ!#]bN!&:14!tE%4!}EW!&/Q0GB!#pP$J!4nI$SJ6O2SJ7!#IV%J5!&:1,J8O!&/U$GB!&:1>GB!&:1'!s1%!%\r3Im!#Ca$nQJ1Q!&:1l!&Kr~!&:-;!&KtX!wK6rO2SJ9!&:'0J9!&:'3GB!&:'>GB!&:''!s1%!wB5n!wB%oQJ!#_g-!&:'jm!wJ~!&:$6mO!&9}sG!/cc%J:!&9}0J:!&9}3GB!&9}>GB!&9}'!s1%!wS5o!wS%pQI~!&9}5GB!#}{,J;!&9}0J;!&9}3GB!&9}>GB!&9}'!s1%!t]5p!t]%qQI}Q!&9}d2!u,$<!x~T!&9}p!#7BT!t1OlQ<mQ!#7-T!&9}/M!&9}KJ5!&9}$J=O2QJ!5tg%!&9}:J=!&9}@GB!&9}>GB!&9}'!s1%!yD5!+9S$IrQI|Q!&9}[!y6Y!&9}m!y6~!$|`&!y6\!&9}$M!&9}KJ5!&9}$J>!#3,$J=!&9}EJ>!&9}@GB!&9}>GB!&9}'!s1%!y>5r!y>%sQI{Q!&9}[!y>Z!&9}l!y>~!%#d&!y>]o!y>+v!y>KYO2SJ?!y>&>!&9}EJ?!&9}@GB!&9}>GB!&9}'!s1%!y>5s!y>%tQIzQ!&9}[!y>Z!&9}l!y>~!%&h&!y>\!&9}$M!&9}KJ5!&9}$J!#lM%J?!&9}EJ@!&9}@GB!&9}>GB!&9}'!s1%!y>5t!y>%uQIyQ!&9}[!y>Y!&9}m!y>~!%,l&!y>]b!y>+i!#3VJ`O2SJA!y>&@!&9}EJA!&9}@GB!&9}>GB!&9}'!s1%!y>5u!y>%vQIxQ!&9}[!y>Z!&9}l!y>~!%0p&!y>\!&9}$M!&9}KJ5!&9}$JB!y>&A!&9}EJB!&9}@GB!&9}>GB!&9}'!s1%!y>5v!y>%w!&9}_!y>Y!&9}=!#[gO!%2l$!x6]M!x6+!&9}>!#[]$JB!&9}EJ6!&9}@GB!&9}>GB!&9}'!s1%!w{5w!&9}IGB!&9}$JCeSJDQJC!&:$~BQHx!&:$2JE!&:$/k!&:$~!&:$hHx!&:$BJF!&:$PHx!&:$-JGQIW!&:$7J!$#^%JHO!&:$<JE!&:$0JH!&:$G@YQ@FQJGO1SJI!&9m>JI!{C$2[O3SJ!/mt-ZO3SJK!%~d>@YQJG!%z0'!/k_,!&7^'YQ@M!tS&L!%}E'!/kg'P!sA&MO!&9OHGKQ!uB0JJQ!&4cC!to-!&4c8!tg,!&4c'!t_:!$d$8!/m/-!/lvF!w#%!&8s%?O1SJNO3SJOQ!/lHI!xP,c!v+4!x',_O3SJP!x'@c!x'0\!x'5c!v:-!/kz'!v:4!t\'fQJI!&7w,J!/rf,@eO3SJQ!t\@f!t\0!/kL+!&7Y'f!t\/f!t\9!wh:!/j},!/jlFJOQ!/j$I@DQGPQJI!&6<,!wL,bQ@kO3SJR!un@o!un0!/ik+!/pH'o!un/o!un;!tJ2dQGRO3SJS!tJ@p!tJ0!/ie+!/o`'p!tJ/p!tJ7!w8:!/i>,!/i,FJOQ!/hDI!u\0!&4B&!6RZ%SJT!ue@w!ue0!/h`+!/mv'w!ue/w!ue9T!&0b2!sz/!/cz+!&3o&A3!sz-!/cg'!sz-!$p]>A7!+'[$JU!vm,!%l%/;O3SJV!v~H1!%nRE=!+'[>JW!wgH!#6}/V!v</!&1a,!&3x0;!%+3-JX!vO-JX!vO7!#7s$!&-W+=Q@yQ!&'~'SJY!&3x1!sQ0!tG/<!tG0Z!&3x,JZ!tG&!&3x4!&2u,>!tG$!&0j+1!&3x&SJ[QJY!&3{F?!&:G9!&3x/Ag!%5t8?!&/cC?!&/cC?!/gY6!&3'/SJ\!u-5>!u-:!&3'3AZ!%;-8>!&29C>!uTD>!uTD>!uT5SJ]p!/m]$!&29qi!&29>i!&+0+h!%{/$SJ^!&-6PjQA!6o8%<SJ_!&-9bx!u/%=9QAz!&2?>z!u/,y!u/'`!u/Q{QA{!u/+a!&+<b:!u/&ZQB<!&2E=B<!&-?+;!u/'b!&+OP=QB=!u/+c!u/cc!u/&{QBe!&2K7!+OA&CSJd!twQfQBf!tw+e!twbG!&8J%>MQG]!&2A=G!&8J+G!&8J%SJf!%|LP^QG!&8M&SJg!u/bEK!u/&nQEJ!&2G7!%48&CSJh!twQeQGe!tw+i!&2Md!+w6$EHO3SJ!~4%!&/s8F!&$v&JkO2SJl!&/s=Jl!wV+Jk!wV'm!&/vRJjQ?BQJlO3SJnQJ!&;0&SJo!&/yI!7B_6SJp!#@P9IO3SJq!#@Pk!7Be>SJr!#8Y%!s$-!#@P0!&/|BH!&/|5SJ!01':!xK$!#F|,!&0&CJ!&0s%!&0&CJ!u]@!#Gp;!%Jx&sQ>qQHrO3SJv!#;~8G!z5+wO2SJxO3SJyQ!&0,'Gc!#>/'HQ21QJy!#<K'!&-]$!z2NJyQJy!y|+{!vd-QJy!tZ$O3SJ!%:/$5QJy!&00'J}Q!&00F!#Se$~Q!&00@!&6G2SK0!&00/JyO3SK1O2SK2O2SK3O2SK4O2SK5O2SK6O2SK7O2SK8O2SK9O2SK:O2SK;!&00&J{QK;!&00$J|QK:Q!&00'Jy!$1a%H!-{@/Jy!$'h%H_O5SK<!s@1Z!s@$dO5SK=!s@1!x:$HiO5SK>!s@0!#qn$HnO5SK?!s@1n!s@$qO5SK@!s=,!#eo%wO5SKAO2SKBO2SKCO2SKDO2SKE!&00'Jv!u9+Q9EQJx!s>&Hs!s>,>nQHr!s>'p!s>-MQHo!s>'k!s>,={QHj!s>'f!s>-ZQH!-EC&Ha!s>-9QH`!&005H[!&00cNO3SKF!#h;RSKG!tEO!&004!tE$H!#iZSCOeSKIO8QKGQK!-6|N!$2?$!u_W!#Dk,!&00U!uZWSeSKK!#;?%H`O2SKL!#;B%H_O2SKMO6SKN!te-YQCZQKLQKMO6O=!v:UhQ=i!v:XO!tS-!&00T!v:W]eSKP!v:'eO2SKQ!v:'dO2SKRO6SKS!te-cQCdQKQQKR!v:X!$+7$!v:WT!tS-!&00T!v:WgeSKU!v:'jO2SK!%n^&HiO2SKWO6SKX!te-mQCnQKVQKW!v:Y[Q>\!v:XY!tS-!&00T!v:WqeSKZ!v:'oO2SK[!v:'nO2SK\O6SK]!te-wQCxQK[QK\!v:Y|Q>}!v:X^!tS-!&00T!v:W{eSK_!v:'rO2SK`!v:'qO2SKaO6SKb!te,!&00$K`QKa!v:X!&00$!v:W!#Pe,!&00U!v:VD6eSKd!#KK&xO2SKe!#KN&wO2SKfO6SK!,Wo,!&00$KeQKf!%|b&K<QKE!#?3+!#A/&!#?32!s>+!#?31!s>,!#?30!s>+!#?31!s>,!#?3$JQHa!&00+H_QD>QKJQKKO8!s-%QKOQ!#61-!&00$!#61,!sK%TQ!#3B-!&00$!#3B,!sK%YQ!|S/!&00$!|S-!sK%^Q!yd0IQDJ!yd/!sK%cQ!vu0LQDM!vu2=QKD!vu-!#Dd%!vu4!s>'!vu3!s>+!vu2!s>'!vu&J!vr$Z!s>,DN!vO$PO8!s-%!v84PQDQ!v8/!sK%!v82SQDT!v8/!sK%!v82VQDW!v8/!sK%!v82YQDZ!v82>QKC!v8-!#G\%!v84!s>'!v83!s>+!v8%J!v5${!s>,D[!uj$UO8!s-%!uS4]QD^!uS/!sK%!uS2`QDa!uS/!sK%!uS2cQDd!uS2?QKB!uS,!#Io&!uS3!s>+!uS&JQHp!&00+HnQDe!u,$ZO8!s-%!tn4gQDh!tn/!sK%!tn2jQDk!tn2@QKA!tn-!#KE%!tn'J!tk$n!s>,Dl!tH$_O8!s-%!t14nQDo!t1-CJQJv!&00+JwQDp!sZ$d!&001J|eSKhQ:5QJ}QK9QDqQJv!&03+JxQDqQHs!&03+Hr!s8$p!&03+Ho!s8$k!&03+Hj!s8$f!&03+He!s8$a!&03+H`!&035H\f!-L9,!&03-j!&03<H\O2SK!/0V&H[O2SKjO6QK!&H0,DuQKIQKiQKjO6SKk!&03^J!&03+Kl!&03[I!sl-!%q<'!%xq%j!&0,8!#I2%QKJQKN!&0,OKlO3SKn!&0,8J!&0,+Ko!&0,[I!sl-p!tK1mO3SKq!%{X'!ue9!&0&6!#9T%!#9q$!&0&F!uY%KoO3SKr!&0&8J!&0&+Ks!&0&[I!sl-t!tH$q!tH$pO3SKu!%~I'KpQ!uoC!&0#9!#8h%!#9,$!&0#F!uf%KsO3SKv!#sw8J!&0#+Kw!&0#[I!sl-x!tH$u!tH$tO3SKy!&%J'KtQ!v#R!&/|:!#8q%!#96$!&/|F!uv%KwO3SKz!#vX8J!&/|+K{!&/|[I!sl-|!tH$y!tH$xO3SK}!&+['KxQ!v7_!&/y=!#9o%!#:4$!&/yF!v-%K{!#yF:J!&/ydI!si+!t?$}!t?$|!t?$!u[&|Q!v;n!&/p>!#;V%!#;s$O9SK~Q!&/s$K8!&/s8G!$%E-L0QENQJF!&/sOK7!&/s2!sm,!&/sGK!$%e&!#hU&!&/s,E!&/s&SL1!sU$zQK5!sU3!&/v+D!&/v&SL2Q:5QJ~QK4!&/y2!tm,!&/y&JN!&/y+JNO2SL3O6QJ~!t7&JNQ!&/y,JN!$%d&QL3!&/y6K3!&/y2!t@,!&/yGK2!tG&HZ!&/y%B!&/y-K0QK1!&/y2!#A2$Jx!s;0!#B1$Hr!s;1p!#@Q%!s;0k!#@T%!s;0f!#@W%!s;0a!#@Z%!&/y7H\QEdQKGQKk!&/y5Ki!&/y7!#@3%O7O9!#>$$!&/y5KL!&/y7!#`k&!sa$OQKS!&/y5KQ!&/y7!#O/&!sa$TQKX!&/y5KV!&/y7!#L3&!sa$YQK]!&/y5K[!&/y7!#It&!sa$^QKb!&/y5K`!&/y7!#HB&!sa$cQKg!&/y5Ke!&/y7!#GM&!&/y%SL!$O{7O!&/|~!&/|~!&/|~!&/|5BQ!%_n%AQ!&'|;A!&'|:A!&'|'!&'k~!&'kNAO1SL5O4SL!t8'!&'k43kO1SL7O1SL8O4SL9!&'k$L:O3SL;O3SL<O3SL=O3SL>O3SL?O3SL@O3SLAO3SLBO3SLCO3SLDO3SLEO3SLFO3SLGQ!&%s1LFQ!&%E1LEQ!%~w1LDQ!%zx1LCQ!%y+1LBQ!%u,1LAQ!%s91L@Q!%oe1L?Q!%mw1L>Q!%mI1L=Q!%k-1L<Q!%f}1L;Q!%fV-L6QL:!%fV6A!y@$!yf,!%fV+A!%fVqAO2SLHQ5sQLH!%fVIAQ6A!%fV1A!%fV+A!%fV3!t1$IQ3o!sN'SLJ!$F}$!s<,aO2SLK!%fV$LIQLJ!s+$KQ8M!s/$I!%fV%LI!%fVEAQ6A!%fV&A!%fV~!%fV<!vj-!sS?LH!%fVM!vK,!%fVP!%f&8L5!%_|AL6!%_|/!~9$!z0gL7!%f&ML7!%f&9L8O2Q!%ew7L9O4eQ!%a'[LGO3O4SLLeQLL!%a'%!%`rFL!#7+&L6!%`r0LM!%`r6LMO4SLNeQLNQ!%]`$!%KG$!%K5$!$eD~!$eD%L5!$eD2LO!$eD~!$eDvL5!$eDBLP!$eDPL5!$eD-LQQLM!$eD7!s@$O4SLR!$eD=LO!$eD0LR!$eDMLQO1SLS!$eD>L!2-m$2[O3SLTQ!$e6CLQ!$e6D!tE%U!$e66!sA%VO!$e6K!u40LT!$e6D!to-!$e68!tg,!$e6'!t_:!$e6uAO1SLWO3SLX!$e6V!v+3!$e$C!wu/!$e$7!wm-c!v+;!tN'fQLS!$e$,LTQ!$drC!tN/!$dr7!tN-f!tN9!$drhLX!$drPLS!$dr,LTQ!$ddC!u`/!$dd7!u`-o!u`;!t<+!$dVB!t</!$dV7!t<-p!t<7!$dVhLX!$dVMLTQ!$d?C!uN/!$d?7!uN-w!uN9!$d?3!sz/!$d?7!sz,!$d?'!sz-!vH9!$d1-!$cxFLXQ!$c7X!u4-!$c75JX!u4-!$b|'!u4/!$a0-J\Q!$\[,J^QJ_QJ`QJaQJbQJcQJdQJeQJfQJgQJhQJiQJmQ!$N#:!$MY-!$MHFLXQ!$L_S!$L9-!$L$OLWO3Q!$K?=!$J[$!$J;$!$IZ$!$IH$!$I:I!#7i$YQK4O2SLZO2SL[O2SL\O2SL]O2SL^O2SL_O2SL`!$H@,L`!$H@'L_Q!#xx'L^Q!#d{'L]!#d{2!#`p$LP!#dhOL\!#dh8LP!#dhIL[Q!#dE'LZQ!#cz$!ui$!#cz8LP!#cz+LW!#cz+LWO2SLaO6QLY!#bY%LW!#cz-LW!#cz+a!#czNLP!#czC!#\z~!#\z~!#\z~!#\zJ!1|t'102!t3$!s'$!tR%!sFJ1!sF5i2d3A0!xO%di2e3A0!,:]$ei2f3P2'!s3$fi2g2CM!s2$g!tu%i2h2C!uS%!7jz$hi2i3C5!sq%ii2j3C7!%<Z$ji2k3C6!xR%ki2l3U2!s@%li2m3U2!t@%mi2n3U2!sz%ni2o3U1!6N-$oi2p3U1!#Ru$pi2q2U!s?%qi2r2U!s>%ri2s2U!sq%si2t4HIMG!s4$ti2u2UO!s2$ui2v4UPB!sN%vi2w4UST!sh%wi2x3US!s3%xi2y3FR!&DY$yi2z3Pz!2]E$zi2{3Pz!wu%{i2|3Pin!s3$|i2}5Pstrm!s5$}i2~2PS!s2$~i303MO!s?$30i311!{/$31i323MZ!s>%2!s9'33_H9pB0133i343HGR!s3$4i353_H8!s3$5!z17!zW/i363_H7!sS$6!sSE73_H!z,$37!sSE83_H5!sS$8!sSC!sF+0!ss;93_H4!ss$9!sSE:3_H3!sS$:!sSE;3_H2!sS$;!sSE<3_H1!sS$<!uwE=3_H!s3$3=!sSE>2_H!sR$>!sR?2!sR$?3Hfl!xv$?i3@3HIN!s`$@i3A4HOUT!s4$A!uDEB5H!zG%013B!tqEC3HPB!sS$C!sSED3HHD!sS$D!sSEE3HPV!sS$E!sSEF2HW!sR$F!sREG2HS!sR$G!sREH3Hsp!sS$H!sS=i3I2RF!wB$Ii3J2Ch!s2$Ji3K2Cp!s2$Ki3L2Cw!s2$Li3M3Hol!s}$Mi3N3Hao!s3$N!weEO4Eout!sT$O!sTEP3Ein!sS$P!ubEQ2Lh!sR$Q!sRER2L!v5%R!sRES2Lw!sR$S!{+ET2HC!sR$!zn%:i3U2MF!s2$U!t8C!sL$;!sLH!}_FV3HR!tY%V!sSC!wNC!sl$=!sLH>!xBEW2Zs!sR$W!sxHJ!v/HK!sLHL!x/C!v{%i3X2MP!s2$X!w/EY2M!}E%Y!tRH!#65EZ3Hpb!sS$Z!syH>!syE[3Har!sS$[!sSE\3Hsc!sS$\!sS'1!{X<]4El!6e/$3]i3^3Eh!s3%^!xxE_3Ew!sS%_!sS=i3`3HS!#;@$`i3a3HRZ!s3$a!t/Eb2H!#8&$b!u>+0!u>;c3HDIpB213ci3d2P!#;X$di3e2P!#<9$ei3f3P1!s?%fi3g3P1!t9$3gi3h3Hs!#5,$hi3i4reg!uP%io").
Qed.

(* ===== +0x154 -> +0x264 -> +0x854 at a header state (not 42 / 666, then not 57) ===== *)

Lemma dhx_blk : forall regs m st,
  HREGS regs -> getr regs 13 = zw st -> hst st ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x848)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 13 = zw st
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m st HRG P13 Hst. open_min. open_hregs HRG.
  destruct Hst as [E|[E|[E|E]]]; subst st;
    [ runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 69)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 73)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 91)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 103)] 8%nat
        [false; true; true] NoReads NoBounds (@nil Z) ];
    ex1; (split; [exact Hms|]); (split; [hregs_via HRG Hfr|]); (split; [reg1 HR Hfr|]); (split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

(* ===== +0x854: the header-state test, to the state's body ===== *)

Definition hd_pc (st : Z) : word :=
  if st =? 69 then ((waddr! (AddrU.f_deflate + 0x864)) : word)
  else if st =? 73 then ((waddr! (AddrU.f_deflate + 0xa9c)) : word)
  else if st =? 91 then ((waddr! (AddrU.f_deflate + 0xc04)) : word)
  else ((waddr! (AddrU.f_deflate + 0xd50)) : word).

Lemma hd_blk : forall regs m st,
  HREGS regs -> getr regs 13 = zw st -> hst st ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x848)) : word) m s6u_rom) (mkst R (hd_pc st) m s6u_rom)
    /\ HREGS R /\ getr R 13 = zw st
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m st HRG P13 Hst. open_min. open_hregs HRG. unfold hd_pc.
  destruct Hst as [E|[E|[E|E]]]; subst st; cbn [Z.eqb Pos.eqb];
    [ runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 69)] 6%nat
        [false; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 73)] 6%nat
        [false; false; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 91)] 6%nat
        [true; true] NoReads NoBounds (@nil Z)
    | runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 103)] 6%nat
        [true; false; true] NoReads NoBounds (@nil Z) ];
    ex1; (split; [exact Hms|]); (split; [hregs_via HRG Hfr|]); (split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

End Walk.
End FXG.
