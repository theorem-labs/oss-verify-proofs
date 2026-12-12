(*                SPEED edition (             ,           ) of this       text: proof-only (    ): its slow runs over a text-local symex_open (E1/SymEx2Tac.symex word for word, its `run` written E1.SymEx2.run, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(*         (Part D, unit E, E15 W2,           ): deflate()'s EXTRA_STATE with a header record, on the set-16 UBSan
   image, on Defl6w_4's kit, W1's record facts (D6U/Defl6x_1: gzx_cells / gzx_apart) and W2's string-state facts
   (D6U/Defl6x_2: HI / SI, call_crc_pbo):
   - from EXTRA_STATE's body at + 0x870: no extra field -> status := NAME_STATE, + 0xacc; else the copy loop
     (memcpy of the extra field into pending_buf, HCRC_UPDATE(beg), gzindex += copy, flush_pending) and the final copy,
     then gzindex := 0, status := NAME_STATE, + 0xacc; or + 0xf4c (the return with pending output);
   - [extra_blk] all of it, against the model's DeflateGz.deflate_extra_state ([gzx_extra], [gzx_extra_eq]). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_4b Crc6u Defl6w_4 Defl6x_1 Defl6x_2 FlushPend6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4 ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.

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
Ltac2 kr_t_Defl6x_3 () := KReplay.lz_vm "#%RiC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z!tRn8GzHeader9gz_h!s0$00C!t+[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR!s|g8!s|%_15HREGS!ye25Logic2eq00C8!x1[PropExec4getrK!{9D!|N>1Z!|G/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!|fx9ds_gzhead!xJkx_19gzx_cells!s{sapart!yK83and00C56Stdlib6ZArith6BinInt1Z2le!xV@1!v}yCds_pending_buf_size!tr>t!sB<3po!xpz:!xp$index!t/y8cs_adler!t,y7ds_strm!vY=add!sC<6modulo!}]_6MemRel4cell!{Ve6Segs6u8s6u_segsK!#<_:3nat!#4M3!sE2!{<m!#;O'8gzh_tex!zi>opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!v2zhcrc!#6em7gzx_buf!t|u9!v++!yQ<4land!uCsstr!wAzna!zMw;gzh_commen!#;182ex00I!#AVZ6CatSim6msteps!#BGgmkst!#5Pk7s6u_romC<!xuk33FXG4Walk6t1a_pc!#L3;4bool00C!sF<andb!sD=negb!#5m<eq!sC>ltbK!tdA!#@0y;set!#@1&!#;L^8DSLayout=p!#A$-!uh=su!uhC2!uh~!#A$&!uhg6p!#?g$!sr^9!#Ia$Tac6reg_in!v9=lis!#>6>!sF%1C4!w>&5Lists4List2In!{`=prod00K!sFA1!#7Bm:gzx_r!#JD$!#B\d<disj_frange!#K<n;!tt$egionsC!#K>7notI!wSA!vt=!#Y'&1!#Ev<of_nat!#;Znnul!#?u_!x9:cell_m!wAs!s|$!#^e-!#;N-or02I!s@;0!s@85False!wY4!s],1!s@9eq!wk>>pow_pos_nonneg!tG8!#V1$!#QW<:pow!sf&!}r+9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!wS$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|d=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!zB4!uq31!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!sXA=!sX0C!y=<4find!y>F8!v$I5!#69C2!soI!x-F7!}R<=mod!~>$bou!uT8!|2,1!#:j[3D6S@DeflSlow6_1_free6wf_lbs!#A?x>ds_lit_bufsize!#7am>!#`:'_hull!v2`3DS68ds6_SIZE!#C6_Z!#C6%8zsl!st%!#Es;mul!t9_7BitsLib2BR!vte!#mC,Fd!supRZ!yoy9ds_wind!#c9z7ds_prev!t+}!#j/_!v:E_!|~`!t-@<ds_hash!t1%!{&f6BR_out!#M@g;dsl_scalars!swh:dsl_array!#5zl9TreeM!s0$tree_len!t{i9dsl_pendA!#L_e9!s7$!w`c!ss&6mapped!u\h8d!#6\&!tfe5!#P,c!te,p!#4Ar6ZIface7arr!#f]o!s~/get!#WIjprev!srkhead!#<yg;z!~oj!sw'9zsl_inpu!#S9e<DeflBlkApi6u:zsl_outA!$&:kKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!|@s3ar!#yZy8cs!yk&!#KU;length!tMy:cs_out_!#A%{<cs_avai!{H$!#]}76eq_in!#EUo<!#_=$_fact!~[i6zp!#@9c!sr'5zp_in!ufo9dsh_flush!s|o8!#=Q$_i!#TB5;ZifyClasses;rew_iff!y[$!xP2Peano2lt!siB5mkrel!#Z5;3nat!#]w44Znat5Nat2Z6inj_l!|R=3fs!sC-!#i/$7ListDef3nth!xF\!#Sa'!#4~%_free3ZRF!tY=snd!$7D@;bv_unsigne!{|k6uApi5dpu_S!sxo8dpu!#n_$!s{n6dpu!|-m!sy,za!#>Eip_zalloc!tpuf!tph8zp_zfre!#Ymku_19frame_img!#>>q6zrh_S8!s|r9zrh!zW$!t#s7zrh_PB1!s}r5zrh_O!#LEe:fields_!#5&^!#Rd3l!s1$!#O%lvals!#y<69nth_error!v}e4DS6u@ds6u!#~r/!#J#k!$>u`!#<\6!#c[$ij!tr_:FillWinMem5!sv$!#:wp:zr!#zP'!#cg:8eqb_spe!$/1<7reflect!$/43!#D>$8!#D>$_rK!#=G96Forall02I!|>_!$%M$8sidecond00C!stgc_deno!|:`!$'7+3mkE!#?-<app!t5i6NoVa!#XZ`!ss,2F0!usjF0'K!xOo5!st_!$RO,4e!#w9$!tjo1K!$`#?5Instr;branch_!sX&!uDo!tNU2!tNp;!vlp3!stf6!#5>$!#vt]!$2`,cell_read_at!#L4=9i!$'n&!#6\;9mod_small!#MhA9and_morph!sOB6eq_iff!#718!#O<$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#P:DappK!$#:?!$,o/!#}^D5Psatz06!sOK2!tLN1!#}k?3!$$_E6!sJF5!sJF3!$Gvd3rdnC!~Wi2ed!$nL:?!s<26BvBase=bytes_le_to_Z!ugF7!#?$B1!#>2e9scs!#>3n=!tj%_of_rev!$8A73and!u2a!t=,7pins_okI!#7un0!$/9D4!y]kvv!v#i8vb_go!#A>k8f!sup7rg!su$I!#:xl!#Fof7flat_ok!sqf6sok_ok!~rK>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#c\8e!#brEe!#:lA7!#dk%!$H5<to_na!#3ci8!y]&!zTj;!vE&ound!$Xcv5dfCx!#CTf9sym!$}6%1!|Qgsentry00K!srm!#IGp3I!vSp!#32f3run!z5j!vP$!ti%!%&L=N00!#k/@5bv_eq!#5]fregs!#5]j_reg!#9+jchang!$0L`!st-sr_pi!$3x`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#D>d!vF+_log!#I-[7CatExec6wbytes!#H>RZ_to_le_!sc$!$V{9x!$_`lu_19HREGS_via!#QF79False!#~lh!$J0'=DI_st!%#Oc!#fQ5!t$&!$i9&!#cs:tra!|ch6s!$7<c!~K,:!$fk$_su!$m1<7div_mo!%$Q<3div!$Qq@neg!$Qq$!sM+5omega8PreOmega1Z;div_0_r_!$}p-!sL5mod!sL'!#hH;:comparison!$^-=7!sL%e!#U;M3!#V8J4!#M0=3Pol!%7ZA!$V&E5!sIE6C!#?Qh6szwrap!#ly<lt!#lyA8BoolSpec!#B%`!#A53<!#cVS6!sXT!#gvp8!stp=!zNK5!sOK!$\q<4lxor!#5375proj2!#LH<ltb_ge!sFAlt!v7p4C3!#D@$7tactics<f_equal_hel!%2:l!$;j0!%;p+!#M;v7finb_pc!u3zset_statu!$`yy:NAME_STATE!#~4i<!#~4-!#@'m<!#=e$!v'%".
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
(* the stops of this file's runs *)
Definition dfCx3 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x944)); (addr! (AddrU.f_deflate + 0x9e8)); (addr! (AddrU.f_deflate + 0xa9c));
       (addr! (AddrU.f_deflate + 0xf1c)); AddrU.f_crc32; AddrU.f_crc32_z; AddrU.f_flush_pending; AddrU.f_memcpy] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx3 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.


(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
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
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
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
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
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
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* this text's runx over symex_open (its own pins / dVB / pv / F0 arguments); goals 1-5 = the five asserts, goal 6 =
   the run goal *)
Local Ltac runx_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCx3 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

Local Abbreviation gzx_cell_m := (Defl6x_1.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1.gzx_apart S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_pending := (DeflKit6u.DI_st_pending ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH).
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH
                                 ltac:(unfold DEFL_K6u, DEFL_FR6u; lia) ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS).
Local Abbreviation SI := (Defl6x_2.SI ds).
Local Abbreviation call_crc_pbo := (Defl6x_2.call_crc_pbo ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fp_pre_HI := (Defl6x_2.fp_pre_HI ds).
Local Abbreviation SI_adler := (Defl6x_2.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2.SI_s ds).

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(* ===== the model's EXTRA_STATE, with the stop state before last_flush := -1 ===== *)

(** one trip of the copy loop, up to its flush_pending *)
Definition ex_trip (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state :=
  let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Fixpoint extra_loopm (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg lft : Z)
  : (deflate_state * Z * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg, lft)
  | Datatypes.S f =>
      if ds_pending_buf_size s <? ds_pending s + lft then
        let x := flush_pending (ex_trip gzh s beg) in
        if negb (ds_pending x =? 0) then inr x
        else extra_loopm f gzh x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
      else inl (s, beg, lft)
  end.

Lemma extra_loopm_eq : forall n gzh s beg lft,
  extra_loop n gzh s beg lft
  = match extra_loopm n gzh s beg lft with inl t => inl t | inr x => inr (set_last_flush x (-1)) end.
Proof.
  induction n as [|n IH]; intros gzh s beg lft; [reflexivity|].
  cbn [extra_loop extra_loopm]. unfold ex_trip.
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [|reflexivity]. cbv zeta.
  match goal with |- context [if negb ?c then _ else _] => destruct (negb c) end; [reflexivity | apply IH].
Qed.

Definition gzx_extra (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_extra h with
  | None => (set_status X NAME_STATE, false)
  | Some _ =>
      let lft := wrap32 (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) in
      match extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat lft))) h X (ds_pending X) lft with
      | inl (s1, beg1, lft1) =>
          let s1 := copy_extra h s1 lft1 in
          let s1 := set_pending s1 (ds_pending s1 + lft1) in
          (set_status (set_gzindex (hcrc_update h s1 beg1) 0) NAME_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_extra_eq : forall h X, ds_status X = EXTRA_STATE ->
  deflate_extra_state h X = let '(st, b) := gzx_extra h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_extra_state, gzx_extra. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_extra h) as [l|]; [|reflexivity]. cbv zeta. rewrite extra_loopm_eq.
  destruct (extra_loopm _ h X _ _) as [[[s1 beg1] lft1]|x]; reflexivity.
Qed.

(* ===== arithmetic and memory helpers ===== *)

Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap32 x = x.
Proof. intros x Hx. rewrite wrap32_mod. apply Z.mod_small. exact Hx. Qed.

Lemma land65535 : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof. intros x. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

Lemma cell_low2of4 : forall segs m a v, cell segs m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 -> cell segs m a 2 v.
Proof.
  intros segs m a v H Ha Ha4. unfold cell in *.
  pose proof (rdn_firstn segs m 4 (zw a) _ 2 H ltac:(lia)) as H2. exact H2.
Qed.

(** the extra field's bytes, read through DI's current memory *)
Lemma gz_extra_cells : forall m1 m X G E N C h l,
  DI m1 m X -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  cells s6u_segs m E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len h) 65535 < 2 ^ 64.
Proof.
  intros m1 m X G E N C h l HDI GC GA EX.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (gzx_cell_m m1 m X) in Ci; [exact Ci | exact HDI | eapply Defl6x_1.disj_sub; [exact AE | lia | cbn; lia] | lia | cbn; lia].
Qed.

(** a block of bytes stored into pending_buf at [i] *)
Lemma DI_pb_upd : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= PBL ->
  DI m1 (wbytes m (zw (PB + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (DeflKit6u.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [dsred; eapply (DeflKit6u.RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | dsred; exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { change (dsl_arrays s6u_segs ?M S (set_pending_buf X ?x)) with (dsl_arrays s6u_segs M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes s6u_segs m PB PBL (arr_get (ds_pending_buf X)) i bs D
                  ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j), (Z.ltb_spec j PBL);
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.

Lemma nth_map_seq0 : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof.
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

(** memcpy(pending_buf + pending, extra + gzindex, off): the model's copy_extra *)
Lemma call_mcx : forall regs m1 m X G E N C h l off (ra' : word),
  DI m1 m X -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (PB + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) -> getr regs 12 = zw off ->
  Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + off <= Z.land (gzh_extra_len h) 65535 ->
  0 <= ds_pending X -> ds_pending X + off <= PBL -> 0 <= off ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (copy_extra h X off)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l off ra' HDI P1 Hret P10 P11 P12 GC GA EX Hg0 Hg1 Hp0 Hp1 Ho.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (Ce & Be & E0 & E1).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (Hdj : PB + ds_pending X + off <= E + ds_gzindex X \/ E + ds_gzindex X + off <= PB + ds_pending X).
  { destruct (Z.eq_dec off 0) as [->|Ne]; [lia|].
    pose proof (gzx_apart3 E _ AE ltac:(lia) ltac:(lia)) as (_ & AEP & _). lia. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) (Z.to_nat off)).
  assert (Hrd : rdn s6u_segs m (zw (E + ds_gzindex X)) (Z.to_nat off) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m E (Z.land (gzh_extra_len h) 65535)); [exact Ce | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  pose proof HDI as (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  destruct (MEMCPY m regs (PB + ds_pending X) (E + ds_gzindex X) (Z.to_nat off) bs ra' Hrd
              ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(eapply mapped_sub; [exact MP | lia | rewrite Z2Nat.id by lia; lia])
              Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & B10 & Hfr).
  exists R, (wbytes m (zw (PB + ds_pending X)) bs). symex_pc_lit_in Hms. split; [exact Hms|].
  split; [| exact Hfr].
  unfold copy_extra. rewrite EX. cbv beta iota zeta.
  assert (Lt : length (buf_take l (ds_gzindex X) off) = Z.to_nat off) by (unfold buf_take; rewrite length_map, length_seq; reflexivity).
  apply DI_pb_upd; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt, Z2Nat.id by lia; lia].
  intros j Hj. rewrite Lt in Hj. subst bs.
  rewrite fbytes_nth by (try lia; intros i Hi; apply Be; rewrite Z2Nat.id in Hi by lia; lia).
  unfold buf_take. rewrite nth_map_seq0 by exact Hj. reflexivity.
Qed.

(* ===== EXTRA_STATE's blocks ===== *)

(** the record's extra pointer (gzhead + 24) and extra_len's low 16 bits (gzhead + 32, lhu) in DI's current memory *)
Local Ltac gz_ext_cells GC GA HDI m1 m X G h CE RE CL :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  let CL4 := fresh "CL4" in let RL := fresh "RL" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & CE & RE & CL4 & RL & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in CE; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia];
  apply (gzx_cell_m m1 m X) in CL4; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia];
  apply cell_low2of4 in CL4; [| lia | lia];
  assert (CL : cell s6u_segs m (G + 32) 2 (Z.land (gzh_extra_len h) 65535))
    by (eapply (SymAux.cell_mod s6u_segs); [exact CL4|]; rewrite land65535; change (8 * Z.of_nat 2) with 16; apply Z.mod_mod; lia);
  clear CL4.

(** + 0x870 with no extra field: status := NAME_STATE, + 0xacc *)
Lemma ex_none : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = None ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x864)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (set_status X NAME_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA EX.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. cbn in Bx. subst E.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
    [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

(** + 0x864 with an extra field (zlib 1.4 registers,                   ): beg := pending (s4), left := (extra_len &
    0xffff) - gzindex (s3); room for it -> the final copy at + 0x9e8; else the first trip's memcpy(pending_buf +
    pending, extra + gzindex, pending_buf_size - pending) (s5 := the copy, ra := + 0x8cc). 1.3.1 kept beg in s5,
    left in s4 / s6 and the copy in s3 *)
Definition ex_some_pc (X : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size X <? ds_pending X + lft then ((waddr! AddrU.f_memcpy) : word)
  else ((waddr! (AddrU.f_deflate + 0x9e8)) : word).

Lemma ex_some : forall regs m1 m X G E N C h l lft,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l ->
  0 <= ds_pending X <= ds_pending_buf_size X -> ds_pending_buf_size X < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 -> lft = Z.land (gzh_extra_len h) 65535 - ds_gzindex X ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x864)) : word) m s6u_rom) (mkst R (ex_some_pc X lft) m s6u_rom)
    /\ HREGS R /\ getr R 20 = zw (ds_pending X) /\ getr R 19 = zw lft
    /\ (ds_pending_buf_size X < ds_pending X + lft ->
        getr R 1 = ((waddr! (AddrU.f_deflate + 0x8cc)) : word) /\ getr R 10 = zw (PB + ds_pending X)
        /\ getr R 11 = zw (E + ds_gzindex X) /\ getr R 12 = zw (ds_pending_buf_size X - ds_pending X)
        /\ getr R 21 = zw (ds_pending_buf_size X - ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l lft HDI HRG EG GC GA EX Hp Hpb Hgz Hlft.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16.
  unfold ex_some_pc. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 200%nat
      [false; false; false; false; false; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X; PB].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 200%nat
      [false; false; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

(** the record's hcrc cell in DI's current memory, with its unsigned value named *)
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

(** + 0x8cc (back from the first trip's memcpy; s5 = the copy, s4 = beg): pending := pending_buf_size;
    HCRC_UPDATE(beg)'s crc32_z call (ra := + 0x918); else gzindex += copy and flush_pending (ra := + 0x930) *)
Definition t1a_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) then ((waddr! AddrU.f_crc32_z) : word)
  else ((waddr! AddrU.f_flush_pending) : word).

Lemma t1_a : forall regs m1 m Y beg c G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 21 = zw c -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending_buf_size Y -> ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x8cc)) : word) m s6u_rom) (mkst R (t1a_pc h Y beg) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = true ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x918)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending_buf_size Y - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = false ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x930)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6x_3 ()) [] "#@2Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1CQ!s%1g0062g007PS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008_S1Eg00:4S1Ff9f8f7O<g00;JS1G!s],5flush!s[$f;O5g00<[S1H!u/%=5S1If<g00><S1JQ!v9$>_S1KQ11!v&$!vO$L!uI%Mg00?=S1Ng00?YS1OQ15Q1MO2dO3O2g00@<S1Pf7O1O3Q!t1$Q1If=Q!t#$Q1K!sw$LO1S1QO1S1RQ1NQ!sk&R!sk&Q1Pf9!sf+Cg00AFS1Sf;O1f8O3g00BfS1Tf>!ug%f6f5O6g00D;S1U!vJ:f:!sS'O:g00EPS1Vg00EkS1Wg00FGS1Xf!x=$YQ1Wf=g00FeS1Zf>O1O2!uO$HOS1[Q1Zf?O1g00HkS1\!uG'!yD&]Q!vS&!s%+!s?&^O1S1_O1S1`O1S1aO2S1bO2Q1VQ1WQ1Xf>O2S1cQ1[f>Q1bO2!sB-g00IHS1dfAO1O2Q1[Q!s2%Q1\Q!t@&!zZ$eO2S1f!sa3JiS1gg00LHS1hfB!t]%i!sn&i!sj-!{<$jO2S1kO2O2f6Q1TfEf@f?f>f=f<O6!s}$[Q1XfA!t2'g00MfS1lfA!v$'2Q!xG%m!t8%nO2Q1k!sU&!x<&NCS1o!sX&!|i$pO2Q1XO3Q!wZ$NcS1qg00OkS1rfFfAg00Q=S1sQ!s%'g00Q\S1t!t1%uO1S1vO1S1wQ1og00R;S1xf=!v@0!}o$yO2S1zO2O5!t]$!u7&SVQ1bO1S1{Q!s]%!v;&!si&!wS,qQ1rfFQ!ud%!u&$!ta,Q1wO1S1|O1S1}O1S1~O1S20g00T3S21!s}$!tD,Q1XQ!s;&!t:$!s2%!vG$!t:7RO2Q!uS'UNS22!sT%!u@,!sT0K!#4t,!z@+23O1S24O1S25O1S26O2Q20f@!tc1f@O2S27Q1[f@!t\<y!t\$g00VgS28!uP78!uP-8!tz,2!tz8mO1S29!t]%?!t]2?!sk$f?!tZ<!ub/^O1S2:!ud%;O1S2<!s{%>!s{,!|o'!stC1!#7h%!ss%=!wE-XGS2>!wE3!t}%{Q!s@%!uo&>!yU1g00YbS2?g00[5S2@f=O1f@g00\QS2A!vF+!#3E1!s%8`O1S2B!tn'!s$/S2CO1S2DO2fFO4!tD%\oS2Eg00^BS2F!tD$?fFO3Q!s;$_]S2G!s;$>fFO3O2!s$Gg00a;S2HQ1>Q1>Q2HQ1B!s%$Vg00aUS2IQ1rg00b^S2Jp,2fxfJQ1JQ1<!ww1!zd/!s%/!s;%_O1S2K!u\7!ub'LQ1NO3S2MfHg00ceS2NO5Q!tA'1g00e6S2Of@fGfFO3f0Q2NO5O3!ww$!#;d91O5S2P!sH$Hg00fQS2Qg00g1S2Rg00gOS2Sg00gmS2TQ2>f@O1Q1XO2O1g00hJS2UfFQ1ZfG!#9,$S2Vg00hgS2W!tF&!#=oFQ1EQ1FfJ!u:$iGS2XfHQ1ZfHO1O2S2YO<!to%!#<K%2!#<K,3O1!v4&ZO2S2[!w>4!w%/!wM4!w61S2\!w93]!t'&^O3S2_!tT<L!tT+`O2S2aQ1PQ1gQ1h!u9$1!#=r$!sb:1!#?V$2b!sj+cO2S2d!sj$lg00jiS2ep,1pO1fGO2!#?O0!sp-24!sh+fO2S2gQ1Pg00l<S2h!vl&!sf'!{@'!#C0$!ti&2QQ!x+$lYS2i!x+[m9S2jQ2YQ1lQ1d!tB$F!t:$!x1-!wl9!wZ+!wK4k!uL&l!uo+!w$$g00n[S2m!v9%O1S2nO3O2S2o!uO,6Q15O1S2p!uW%g00ogS2qf0g0114S2rQ2pQ2ZQ!s/&`!s/'c!s/'f!s/&!wv/!#9R$s!w4+t!sJ32:!sB&g011TS2uQ2pO1S2vO3!s$,S2wO2Q2iO3S2x!x?,3f!{Z$yQ1IfLf1O2O3!uC%i201rpB1120!x,'i211MpB0121O2i221R!s3$2O2f0!#@H%CO!#AT'lfDQ!#@-4Q1ofDQ!#?y-!#8s%IfD!#8T$Q1x!~U%!#8O4!s@%O!#>~&@!#>~5I!tG&pO2Q20Q21!sX$!#>Y3@!#>Y,@!#>Y5!sm'!#>Y'Q22!td3!sO/!#>/&C!#<P1!v-$[fC!t/&S2z!t25!#>/$Q28!ty78!ty-8!tP,!ty5!#=z&B!tP2B!tP%B!tP+{!sa5!#=`%A!sa2A!sa%A!v<;!#=P+!#7Q'!#=K7!u8,>!wz22?Q2@f@O1fCQ!#=<$@O1Q2DO2fIO4!sH$EQ2F!sH$BfIO3!s6$G!s6$AfI!#<@J!t\'lfE!zQ:E!zQ7JfE!zQ,A!zQ<!#JV+!sL&!zQ2J!tG&!zQ,A!zQ7A!zQ-A!zQ6!sm'!zQ0A!zQ6!sO&!zQ'D!xD2D!xD%D!t/<!zN,!tv68!tv-8!tM,!sm5!zN'!{x&!{_/!sH'<!zp0!zW/!sH'!yw0A!yw<!ta,>!wH2!yw%AO1fD!yw&A!yw'J!yw/AO1fCfJ!yw+A!z/$J!ywIQ!#C26Q2IQ1r!#Ae'NQ2MfLQ!#Ay0Q2OfDfKfJ!#At1!#AX&Q2QQ2RQ2SQ!#AD$DO!#AD&Q2UfJQ1ZfK!#A?&|Q!#A:VNf1Q2XfLQ1ZfL!#A5$}!#<&$!#?e-!#?H-L!#?H4!#>{&Q!#>v'K!#>v/2gQ1PQ!#>T$L!sD,!v]'!#>T3|Q!#>OV!uA$jQ2}!#>J%LO1fJ!t0$<Q!#=:,2pQ!#;F'!#;=$P!#;=-!#;80!#;3&!#;--WQ1lfG!#3N9H!#3N6MfH!#3N+D!#3N;D!#3N,D!#3N5MQ1l!t/'!#3N$D!#3N6D!#3N,D!#3N5!sm'!#3N/D!#3N5!sO&!#3N&G!#3N1G!#3N$G!#9O'~!t25!#3Q+!ty68!ty-8!tP,!ty5!#3Q&F!tP2F!tP%F!tP'30!sa5!#3j%E!sa2E!sa%E!v<;!#4$0D!#4$;!u8,>!wz2!#4$$DO1fG!#4$%D!#4$&M!#4$-DO1fFfM!#4$'DO1fEfM!#4$I1!z:-I!z:7NfI!z:,E!z:<E!z:-E!z:6NQ1l!t/'!z:%E!z:7E!z:-E!z:6!sm'!z:0E!z:6!sO&!z:'H!x,2HO2S31Q1[fH!t2<!z:,!ty68!ty-8!tP,!sm5!z:'!{d&!{K/!sH'<!z\0!zC/!sH'!yc0E!yc<!ta,>!wK2!yc%EO1fH!yc&E!yc'N!yc/EO1fGfN!yc+E!ys$N!ycG!#:cFRQ2MfP!#:c5HfOfN!#:cIH!#:c/NQ1ZfO!#:c%32!#:cWR!#:c$PQ1ZfPO1O2S33!#:c@P!#:cFO!#:c;P!sD,!v]'!#:c232!#:cW!uA$jQ33!#:c%PO1fN!t0$!#:cAT!#:cP!#3:&K!#3:6QfL!#3:+H!#3:;H!#3:,H!#3:5QQ1lfL!#3:-H!#3:6H!#3:,H!#3:5!sm'!#3:/H!#3:5!sO&!#3:&K!#3:1K!t4$fK!#8|'4!t25!#3:+!ty68!ty-8!tP,!ty5!#3:&J!tP2J!tP%J!tP+!u36!#3S%I!sa2I!sa%I!v<;!#3i0H!#3i;!u8,>!wz2!#3i$HO1fK!#3i%H!#3i&Q!#3i-HO1fJfQ!#3i'HO1fIfQ!#3iG!u++RfM!yx,I!yx<I!yx-I!yx6RQ1lfM!yx/I!yx7I!yx-I!yx6!sm'!yx0I!yx6!sO&!yx'L!wk2L!wk%L!t/<!yu,!tv68!tv-8!tM,!sm5!yu'!{G&!{-/!sH'<!z?03!u96!yF0I!yF<!ta,>!wH2!yF%IO1fL!yF&I!yF'R!yF/IO1fKfR!yF+I!yV$R!yFE!#:/FVQ2MfT!#:/5LfSfR!#:/IL!#://RQ1ZfS!#:/&6!#:/WV!#:/$TQ1ZfT!#:/$7!#:/@T!#:/FS!#:/;T!sD,!v]'!#:/36!#:/WV!#:/%7!#:/%TO1fR!t0$!#:/AX!#:/P!z[$TfO!~u,K!~u<L!~u-L!~u6UQ1lfP!~u/L!~u7L!~u-L!~u6!sm'!~u0L!~u6!sO&!~u'O!~u2O!~u%O!#8E'8!t25!~x,!ty68!ty-8!tP,!ty5!~x'N!tP2N!tP%N!tP+9!sa5!#39%M!sa2M!sa%M!v<;!#3O0L!#3O;!u8,>!wz2!#3O$LO1fO!#3O%L!#3O&U!#3O-LO1fNfU!#3O'LO1fMfU!#3OE1!yU1M!yU-M!yU6VQ1lfQ!yU/M!yU7M!yU-M!yU6!sm'!yU0M!yU6!sO&!yU'P!wH2P!wH%P!t/<!yR,!tv68!tv-8!tM,!sm5!yR'!z|&!zc/!sH'<!yt0!y[/!sH'!x{0M!x{<!ta,>!wH2!x{%MO1fP!x{&M!x{'V!x{/MO1fOfV!x{+M!y3$V!x{C!#9JFZQ2MfX!#9J5PfWfV!#9JIP!#9J/VQ1ZfW!#9J&:!#9JWZ!#9J$XQ1ZfX!#9J$;!#9J@X!#9JFW!#9J;X!sD,!v]'!#9J3:!#9JWZ!#9J%;!#9J%XO1fV!t0$!#9JA\!#9JP!~R-O!~R-O!~R6YQ1lfT!~R/P!~R7P!~R-P!~R6!sm'!~R0P!~R6!sO&!~R'S!~R2S!~R%S!#7W'<!t25!~U,!ty68!ty-8!tP,!ty5!~U'R!tP2!u8$[fR!tP+=!sa5!~n&Q!sa2Q!sa%Q!v<;!#3+0P!#3+;!u8,!sL&!#3+1PO1fS!#3+%P!#3+&Y!#3+-PO1fRfY!#3+'PO1fQfY!#3+C!u$+ZQ1lfU!y,/Q!y,7Q!y,-Q!y,6!sm'!y,0Q!y,6!sO&!y,'T!vx2T!vx%T!t/<!y&,!tv68!tv-8!tM,!sm5!y&'!zT&!z;/!sH'<!yL0!y3/!sH'!xS0Q!xS<!ta,!sL&!xS2QO1fT!xS&Q!xS'Z!xS/QO1fSfZ!xS+Q!xc$Z!xSA!#8WF^Q2Mf\!#8W5Tf[fZ!#8WIT!#8W/ZQ1Zf[!#8W&>!#8WW^!#8W$\Q1Zf\!#8W$?!#8W@\!#8WF[!#8W;\!sD,!v]'!#8W3>!#8WW^!#8W%?!#8W%\O1fZ!t0$!#8WA`!#J{U\Q1lfW!~&/S!~&7T!~&-T!~&6]Q1lfX!~&2T!~&6!sO&!~&'W!~&2W!~&%W!#6_'@!t25!~,,T!~,7!ty,8!tP,!ty5!~,'V!tP2V!tP%V!tP+A!sa5!~F&U!sa2U!sa%U!v<;!~\1T!~\<!u8,!sL&!~\2TO1fW!~\&T!~\']!~\/TO1fVf]!~\+TO1fUf]!~\B!vg01fU!xb-U!xb6^Q1lfY!xb2U!xb6!sO&!xb'X!vU2X!vU%X!t/<!x_,U!x_7!tv,8!tM,!sm5!x_'!z1&!yp/!sH'<!y%0!xh/!sH'!x00U!x0<!ta,!sL&!x02UO1fX!x0&U!x0'^!x0/UO1fWf^!x0+U!x@$^!x0?!#7dFbQ2Mf`!#7d5Xf_f^!#7dIX!#7d/^Q1Zf_!#7d&B!#7dWb!#7d$`Q1Zf`!#7d$C!#7d@`!#7dF_!#7d;`!sD,!v]'!#7d3B!#7dWb!#7d%C!#7d%`O1f^!t0$!#7dAd!#I=V!}_$W!}_-W!}_6aQ1lf\!}_2X!}_6!sO&!}_'[!}_2[!}_%[!#5q'D!t25!}b,X!}b7X!}b-X!}b6!tP'!}b&Z!tP2Z!tP%Z!tP+E!sa5!}{&Y!sa2Y!sa%Y!v<;!~91X!~9<!u8,!sL&!~92XO1f[!~9&X!~9'a!~9/XO1fZfa!~9+XO1fYfa!~9@!t|+bQ1lf]!x:2Y!x:6!sO&!x:'\!v,2\!v,%\!v,4!t/'!x7,Y!x77Y!x7-Y!x76!tM'9!ya0!yH/!sH'<!xY0!x@/!sH'!w`0Y!w`<!ta,!sL&!w`2YO1f\!w`&Y!w`'b!w`/YO1f[fb!w`+Y!wp$b!w`=!#6qFfQ2Mfd!#6q5\fcfb!#6qI\!#6q/bQ1Zfc!#6q&F!#6qWf!#6q$dQ1Zfd!#6q$G!#6q@d!#6qFc!#6q;d!sD,!v]'!#6q3F!#6qWf!#6q%G!#6q%dO1f!xj$!#6qBh!#GWUdQ1lf_!}72[!}76eQ1lf`!}7+_!}72_!}7%_!#4y'H!sa4!}:-\!}:7\!}:-\!}:6!tP'!}:&^!tP2^!tP%^!tP+I!sa5!}S&]!sa2]!sa%]!#3D3!s^'!}i0\!}i<!u8,!sL&!}i2\O1f_!}i&\!}i'e!}i/\O1f^fe!}i+\O1f]fe!}i>!tz+fQ1lfa!wg+`!uZ2`!uZ%`!uZ4!s^&!wd-]!wd7]!wd-]!wd6!tM'9!y60!xu/!sH'<!x-0!wm/!sH'!w50]!w5<!ta,!sL&!w52]O1f`!w5&]!w5'f!w5/]O1f_ff!w5+]!wE$f!w5;!#5vFjQ2Mfh!#5v5`fgff!#5vI`!#5v/fQ1Zfg!#5v&J!#5vWj!#5v$hQ1Zfh!#5v$K!#5v@h!#5vFg!#5v;h!sD,!v]'!#5v3J!#5vWj!#5v%K!#5v%hO1ff!t0$!#5vAl!#5vUhQ1lfc!|d+b!|d2c!|d%c!#3{'L!{4,iQ1lfd!|g/`!|g7`!|g-`!|g6!sm&!|g'!tP3b!tP%b!tP+M!sa5!}$&a!sa2a!sa%a!~q4!s^'!}>0`!}><!u8,!sL&!}>2`O1fc!}>&`!}>'i!}>/`O1fbfi!}>+`O1fafi!}><!u</d!u<%d!u<4jQ1lfe!wF/a!wF7a!wF-a!wF6!sm&!wF'c!#4e%L!sH5<!wh0!wO/!sH'!vo0a!vo<!ta,!sL&!vo2aO1fd!vo&a!vo'j!vo/aO1fcfj!vo+a!w#$j!vo9!#5,FnQ2Mfl!#5,5dfkfj!#5,Id!#5,/jQ1Zfk!#5,&N!#5,Wn!#5,$lQ1Zfl!#5,$O!#5,@l!#5,Fk!#5,;l!sD,!v]'!#5,3N!#5,Wn!#5,%O!#5,%lO1fj!t0$!#5,Ap!#SpWff!|F%f!#3?'P!zn,mQ1lfh!|I/d!|I7d!|I-d!|I6!sm&!|I'f!|#&!t75!|I'e!#4P1e!tr%e!~:4!s^'!|_0d!|_<!tw,!sL&!|_2dO1fg!|_&d!|_'m!|_/dO1fffm!|_+dO1fefm!|_:!tv+nQ1lfi!vg/e!vg7e!vg-e!vg6!sm&!vg'g!vE2g!vE%g!vE4!s^'<!wG<!sH'!vg0e!vg<!tw,!sL&!vg2eO1fh!vg&e!vg'n!vg/eO1fgfn!vg+e!vw$n!vg7!#4FFrQ2Mfp!#4F5hfofn!#4FIh!#4F/nQ1Zfo!#4F&Q!#4FWr!#4F$pQ1Zfp!#4F$R!#4F@p!#4FFo!#4F;!sD-!v]'!#4F3Q!#4FWr!#4F%R!#4F%pO1fn!t0$!#4FAt!#BMUpQ1lfk!|>/g!|>7h!|>-h!|>6qQ1lfl!|>+j!|>2j!|>%j!#5Q'S!sa5!|A&i!sa2!%<d$fi!|y4!s^'!|W0h!|W<!u8,!sL&!|W2hO1fk!|W&h!|W'q!|W/hO1fjfq!|W+hO1fifq!|W8!v]2i!v]-i!v]6rQ1lfm!v]+k!uz2k!uz%k!uz4!s^'<!w=0!v|/!sH'!vD0i!vD<!tw,!sL&!vD2iO1fl!vD&i!vD'r!vD/iO1fkfr!vD+i!vT$r!vD5!#3sFvQ2Mft!#3s5lfsfr!#3sIl!#3s/rQ1Zfs!#3s&T!#3sWv!#3s$tQ1Zft!#3s$U!#3s@t!#3sFs!#3s;t!sD,!v]'!#3s3T!#3sWv!#3s%U!#3s%tO1fr!t0$!#3sAx!#n,Y8!#EX$!{s&k!{s6uQ1lfp!{s+n!{s2n!{s%n!#3R'V!sa5!{v&m!sa2m!sa%m!|V4!s^'!|40l!|4<l!|4-l!|46lO1fo!|4&l!|4'u!|4/lO1fnfu!|4+lO1fmfu!|46!tr+vQ1lfq!v5+o!uR2o!uR%o!uR4!s^'<!vm0!vT/!sH'!ut0m!ut<m!ut-m!ut6mO1fp!ut&m!ut'v!ut/mO1fofv!ut+m!v+$v!ut3!#3$FzQ2Mfx!#3$5pfwfv!#3$Ip!#3$/vQ1Zfw!#3$&W!#3$Wz!#3$$xQ1Zfx!#3$$X!#3$@x!#3$Fw!#3$;x!sD,O!#3$:W!#3$Wz!#3$%X!#3$%xO1fvO!#3$E|!#?uUxQ1lfs!{K+q!{K2r!{K%r!~Z+Y!{+,yQ1lft!{N+!sa3q!sa%q!|-4!s^'!{d0p!{d<p!{d-p!{d6pO1fs!{d&p!{d'y!{d/pO1frfy!{d+pO1fqfy!{d4!u4/s!u4%s!u44zQ1lfu!ul+r!~<&Y!sH5!uV0q!uV<q!uV-q!uV6qO1ft!uV&q!uV'z!uV/qO1fsfz!uV+q!uf$z!uV1!~:G~Q2Mf|!~:6tf{fz!~:Jt!~:0zQ1Zf{!~:'Z!~:X~!~:%|Q1Zf|!~:%[!~:A|!~:G{!~:<|!sD,O!~:;Z!~:X~!~:&[!~:&|O1fzO!~:Ep+01A!#XTXu!{0%u!}y+\!zi,}Q1lfx!{3+u!{3&!sH6!{30t!{3<t!{3-t!{36tO1fw!{3&t!{3'}!{3/tO1fvf}!{3+tO1fuf}!{32!tn+~Q1lfy!u8+v!#431v!us%v!}}4!s^'!uN0u!uN<u!uN-u!uN6uO1fx!uN&u!uN'~!uN/uO1fwf~!uN+u!u^$~!uN/!}YFp+01CQ2M!x~$!}_6!sG$@f~!}bJx!}b0~Q1Z!sf$!}e']!}eW!tq$!}h$!ts%!sz%A!}n%^!}n@!sO'!}qC!ts%!}t:!sk&!sJ-O!}z;]!}zW!uV+jQ3^!}}%!tA&f~O!~$IE!#=?T!vj&lf{!{R+x!{R2y!{R%y!{R3p+01BQ1lf|!{U2x!{U<x!{U-x!{U6xO1f{!{U&x!{U&!t5$!{X/xO1fz!s<%!{['xO1fy!s9&O!~+1!u<'z!u<%z!u<7CQ1lf}!u<2y!u<<y!u<-y!u<6yO1f|!u<&y!u<-C!u</yO1f{!s<%!u<'y!uO'C!u<,!}rJG!}r&E!}r6|p+01D!s~&!}uH|!}u/!v?&!{f$D!}x'_!}x[G!}x+E!sz&E!}x%`!}xDE!}xJD!}x?E!sJ0O!}x;_!}x[G!}x&`!}x,!tA&CO!}{II!#<}X|!{F%|!{F7FQ1lp!#8$$!{I0|!{I<|!{I-|!{I6|!#5_%!{L&|!{L-F!{L/|O1f~!s<%!{L'|O1f}!s9&O!}`/!t|'G!t|&B!t|2}!t|<}!t|-}!t|6}!t|%A!t|&}!t|-G!t|/!sN&@!s?%!u#'}!u:'G!u#'!}KJK!}K&I!}K5!t]$p+01H!t#&!}NG!s[$!}Q3G!{?&H!}Q'a!}Q[K!}Q+I!sz&I!}Q%b!}QDI!}QJH!}Q?I!sJ0!}Q<a!}Q[K!}Q&b!}Q,!tA&G!}QJM!#<NXI!{7&!%_y1p!#AI$!{:9p!#@j&!{=%!s5&!{@3p!#?z+!%Y7%!sO'!{F'!%Y=-!sT-C!sB%!{I&!s?-B!s?&O!#<02!tc'B!tc1B!tc9B!st%E!tc,B!tc-K!tc2!sT&D!sB%!tc-B!t|-K!tc%!}2JO!}2&M!}29Ep+01L!s}&!}2KE!}23K!zx&L!}2'c!}2[O!}2+M!sz&M!}2%d!}2DM!}2JL!}2?M!sJ0!}2<c!}2[O!}2&d!}2,!tA&K!}2JQ!$z;X!x$%D!zs1D!zs9!#=?%H!zs,E!zs-N!zs2!sT&!zf$N!zs/!s?&F!s?&O2O2f~Q!&6Z;p+01Jp+0!u]%H!sz+FO:!u=$!&:z$124S3eg012KS3f!s<%O2S3gg012kS3h!s9%f1f0O4g013KS3iO3S3jg014aS3kg0161!tR:O5S3l!#4T%Nf2O2f1!w1'i231w!w6$3i241o!s1$4Q1Vg017HS3m!wo$!#3V$Q1XO3O1Q3kQ3!sr$K!vi,!%F,&!s~'!sh&aS3nQ1CO1!sm$?Q!s4&O1S3o!w/&HO1g018AS3p!sE'f0O2S3qO3!t9/1lg018cS3rg019Cf!{}$!%~U&O2S3s!uJ,51l!u?$5Q!tM-3o!x0&HO1Q!t+1JQ!sd,!s_%!#4:MT!#4:%R!#4:8!xk$Qp+01P!#4:LJ!#4:2P!~$&Q!#4:&t!#4:ZT!#4:'R!sz&R!v^%u!#4:CR!#4:IQ!#4:>R!sJ0!#4:;t!#4:ZT!#4:%u!#4:+!tA&P!#4:IV!#4:PCQ1CQ3j!yd%!|t&P!|t1!|o%!|j+Q!|e/M!|e4N!|e,K!|e5!{93F!sN'!{91N!{94!{r8!s_5M!{r8g01:V!wNF!wH$p+01S!w?$!v,&OQ2=O2S3v!#AT/!%E:&S3wp+01Jg01;l!s~>!|]$N!tr$p!#=v'Q2=!~c$7O1S3xQ3vp+01Dg01=CS3y!ub$gQ!#6>&Q1XQ3xO4!s7,2=!s7$S3zO3g01=]S3{!s[4pQ1pO4Q3zO3S3|Q!sH6R!s}&!sH$}!sH626!sj/~!sj7y!sj-40!sj79!sj-41!sH7<!sH/2!sH-z!s:&3g01>7S44O2S45O2S46O2S47O2S48O2S49O2S4:O2Q3yQ3|Q4:!s/$}Q49!s/$~Q48Q3yQ40Q47!s/$1Q46!s/$2Q45g01>TQ43Q44g01>nS4;!tM%O2!&/5-O3O3Q3e!th'iO3eg01?HS4<Q1!$g{$S4=Q1[Q1XQ1]O2S4>!#Rg$!$4p%!s?%zO2S4?!zi+000S4@!sN'!s\$Ag01@0S4Bg01@LS4C!t,%!}P%0000i262Ha!~,$6S4DQ4AQ4B!si'!t-$E!{q-6S4FQ!tr&aO2S4GQ!tg,a!tg,b!#3g&!td'H!t#&!tO&a!tO,!tI'I!tI1!sh/!sF$J!tF'jO2S4K!tF-j!tF,kO2S4L!tI1M!tI1j!tI5N!tI1!sk$O!tL1P!tL'eO2S4Q!tL-e!tL,f!ul3R!tI1e!tI5S!tI1f!ul3Tg01A0S4Up+01!%,U$S4!#Xb%!s9$O2!sb'!sA$W!s4'op+01Y!s<$!td3XQ4U!#40%!%&:&S4Y!s_&!s>+O2Q4E!st+!s>&V!#O6&!sy2Z!}3$ug01AaS4[O1Q3nQ4[O1g01BMS4\Q1Cf1O2S4]g01BkS4^Q1C!sE$CIS4_g01CmS4`!s;'DXS4ag01E7S4bQ4bg01EWS4cg01F7S4d!#Db$FbS4e!s1%GES4!#De$3O2S4gg01GhS4!~v$2=O2O3S4ig01HKS4jQ4iO4g01I2S4kO7g01IRQ!tK&Q4cO2S4lg01J4f0f2Q4;Q2QQ2WO2S4m!#=4$g01Jff0f2O!%mI$dg01KR!tM$Xf1O3O4S4ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y0$:!sr$!%jE$lf0!#94$4oQ4oO!#<4$:f0p+01ZO1i2;7__arith!so$;i2<7__sat22!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%30!s7$Di2E!s7&1!s7$EO@Q4=Q4@Q4DQ4FQ4GQ4HQ4IQ4JQ4KQ4MQ4NQ4PQ4QQ4RQ4SQ4TQ4VQ4XQ4YQ!z1'Q!z+/Q4]Q!yp,L1S4p!xF,aQ!ya$Q4cQ4_!s=9dQ1CQ!yK%1XO2S4qg01LUS4rQ4gO4Q4kO7S4sg01M<S4tQ4bO1!ssBqg01M^S4u!z3$!sh$O8Q4lQ4n!y/%!x{%!xr%!xj%S4v!tP$[Q1Xf0O2S4w!}>'lf1!xz&x!#30/:S4y!y$&p+01FO!xi%;!xo%!xd%!xY%!xN%!xC%!x8%!x,%!wz%!wo%!wd%!wb1!wV/!wn/!wbWQ!w]Xe!s+$g!wf'nO2O3Q4ug01NES4z!x%-]O2S4{Q1<O3S4|!w~+}Q!wyI!t7%i!st&3xO2S4~!t:$Q!st+!x2C!tV$W!}s%!&0z'S5!&17%Q4x!s~$!s<$!x5/!x2-B!x2h!t=%3vQ3r!&\s$51!tE&ef:OB!#`S+SQ!#Es$3wO5g01NhS52!#8C%!%_=$!x}0!xJ2g01OOS53!vq&!xT'!|#AQ4rQ!w}&{Q10Q1:O1O3S54!ww'55!w&;Q4?f!#3[$;i2F6__sat!s6%Fi2G!s6%!#3j$G!#MY%!#:e0!%a_&S56!#=T$56!#:u%!sJ,!%\-&!to$;Q1Cf0O2!#7:$f0!sM,N!#;X&3g01Om!#I#%3HWF!#Yt$1W!#TQ&g01QBS57!sI$!#ZO&!s5+Q1fO2S58O2g01Rg!#K0B!&W<'ra!#J=$,2H!#Od$p!#KB'p!#S~'p+01IO@Q1VQ3{!y&%!sR$!&Yh01!#Jc$59O1S5:!#RI$S5;O2S5<p,1S!#?Q%lp,1Sg01TAO2S5=!so$!#\Z&!t+%5<Q!&Pw'!sZ&!s7+g01UKO2S5>!s_-!vB$!tF%?g01VYS5@!v9-!}9$5!t=$B!u70UQ!tm%C!#T+'!t>,!s7&Q!s^%D!sU$!#@G+!u#2C!uV,!uH%U!sG3!uH2!u5%!sL%!tc2V!tc$!t`2!tO%V!tO/!#YTI^!#YT%\!#YT8!x^$[p+01Z!#YTLT!#YT2Z!#WB%!%P'&5E!#YTZ^!#YT'\!sz&!%P4$5F!#YTC\!#YTI[!#YT>\!sJ0O!#YT95E!#YTZ!%PC%5F!#YT+!tA&!%PIFp+01!%PLP!yp/W!yp$!zi3W!zi1!sQ%X!zC&!zs6X!zs7Y!|X&G!zv8Y!zv0!{|,G!t/8Y!t/7Z!{|=Z!wh-!{zIb!{z&`!{z9!z=$_p+01^!{zMX!{z3^!yh&!%HA&5H!{z[b!{z+`!sz&!%HJ$5I!{zD`!{zJ_!{z?`!sJ0!{z<H!{z[!%HY%5I!{z,!tA&^!{zJd!{z\[!{O=[!zF7]!zF=]!v4,p!|Q$!u}Sp+01a!ut%<!#ln$W6S5JQ1r!&oA3!&k+7!s;'2s!#<i$!&k6,S5LO1S5M!s8,!s<%N!t$71Q!sO5O!tQ:1Q5L!sR1O1S5Pg01X=!uh=O6S5Q!v51Q5A!u{,O;!uv%YLS5R!vcPc!sk$g01Z[S5S!ss%1g01\;S5T!s5,]YS5U!s5&!|9&aO1O?!|5'Cg01_7S5V!sJ'5V!#BV&3!sJ/`WS5W!sJ+W!sJ-HQ1CQ57!sB+!#C>'!$/KPg!#4Y%e!#4Y8]p+0!|@%c!#4YL]!#4Y2c!~G&d!#4Y&X!#4YZg!#4Y'e!sz&e!#4Y$Y!#4YCe!yU&!#4YBd!#4Y>e!sJ0!#4Y;X!#4YZg!#4Y%Y!#4Y+!tA&c!#4YIi!#4YO!~\%5NQ5OQ5PQ!|C:!xo&;Q1VQ!|>Rf!wr%!|9%dO1Q!|4%!s0$U!s0'!wg%d!|/0Q!|&%d!|&:Q!{}%d!{}>d!{}8!u9Ug!u>$!u9&e!u9+e!u9+e!u9+e!u97e!u9Ae!u9>e!u95!~6Jk!~6&i!~69ap+0!u%%g!~6Ma!~63g!{|&h!~6'Z!~6[k!~6+i!sz&i!~6%[!~6Di!~6Jh!~6?i!sJ0!~6<Z!~6[k!~6&[!~6,!tA&g!~6Jm!~6Q!{IQi!us$!{I&g!{I+g!{I+g!{I+g!{I7h!{IAh!{I>h!{I6!t+2i!t+Ai!t+>i!t+3!|MJo!|M&m!|M9ep+0!#C6$k!|MMe!|M3k!z;&l!|M'\!|M[o!|M+m!sz&m!|M%]!|MDm!|MJl!|M?m!sJ0!|M<\!|M[o!|M&]!|M,!tA&k!|MI21!$+bP!z<-k!z<Al!z<>l!z<4!sc2m!sc>m!sc1!zwI23!zw%21!zw9ip+020!vq$!zwMi!zw3o!xe%20!zw'^!zwZ23!zw'21!sz&1!zw%_!zwC21!zwI!xV$!zw;21!sJ0!zw<^!zwZ!uV%jQ5_!zw+!tA&1o!zwJ5!zwW!ys$o!ys=20!ys1g01b:!#D8E22!u8$f=!#PO&cES5`!s_/!sK%!v5'!ue$8!sQ%dVS5a!#l<$!sH&!sD$!$?r%efS5b!v=&!s8%gCS5c!sV-p!sV0hRS5d!tt,+022!wg$g01i_S5e!t4+g01jiS5f!x,%!s?&!#eU/3Q1=!$7X&A!sv%f0O1Q4tQ1@O1S5gO3O1S5h!sK,+024f1O1Q!sB%!wc%i2H1x!wh$H!wh'!s$%!tG$!vD43!vD/2!vD$Q!v?+3!v?'2!$F5$!v:%2!v:$Q!v5+3!se,!sL%!v013!uj/!sx$Q!u~13!u~5!u\25!u\4!uW5!#4HI8!#4H%6!#4H8n!t=$!vx$!#4HLn!#4H124!~6&5!#4H&i!#4HZ8!#4H'6!sz&6!#4H$j!#4HC6!#4HI5!#4H>6!sJ0O!#4H:i!#4HZ8!#4H%j!#4H+!tA&4O!#4HH:!#EhP!{g45!{g/4!{g26!{g'5!{g/5!{g26!se'5!{g86!{S/6!{g66!{gD8!{gG!u//7!u/'6!u//6!u/27!u/'6!u/87!ts/7!u/67!u/D9!u/D!}nJ<!}n&:!}n8!#8`$9!vI$!}nL!#4w$!}n/8!{\&9!}n'k!}n[<!}n+:!sz&:!}n%l!}nD:!}nJ9!}n?:!sJ0O!}n;k!}n[<!}n&l!}n,!tA&8O!}nI>!}nQ!{?'9!{?'8!{?/9!{?2:!{?'9!{?8:!{'/:!{?6:!{?D<!{?E!tl+:!tl2;!tl':!tl8;!tX/;!tl6;!tlD=!tlB!}'J@!}'&>!}'96!t9$!v+$!}'M6!}'3<!zq&=!}''m!}'[@!}'+>!sz&>!}'%n!}'D>!}'J=!}'?>!sJ0!}'<m!}'[@!}'&n!}',!tA&<!}'JB!}'Q!z|$<!z|2>!z|'=!z|8>!zh/>!z|6>!z|D@!z|C!t]/?!t]'>!t]8?!tI/?!t]6?!t]DA!t]@!|YJD!|Y&B!|Y9:!t7$!us$!|YM:!|Y3@!zG&A!|Y'o!|Y[D!|Y+B!sz&B!|Y%p!|YDB!|YJA!|Y?B!sJ0!|Y<o!|Y[D!|Y&p!|Y,!tA&@!|YJF!|YQ!zm'A!zm'@!zm8B!zY/B!zm6B!zmDD!zmA!tB5C!t-/C!tB6C!tBDE!tB>!|/JH!|/&F!|/9!{W$E!uV$!|/M>!|/3D!yu&E!|/'q!|/[H!|/+F!sz&F!|/%r!|/DF!|/JE!|/?F!sJ0!|/<q!|/[H!|/&r!|/,!tA&D!|/JJ!|/Q!zR1E!z>/F!zR6F!zRDH!zR?!sn+G!t&6G!t&DI!t&<!{TJL!{T&J!{T9B!t3$!u<$!{TMB!{T3H!yB&I!{T's!{T[L!{T+J!sz&J!{T%t!{TDJ!{TJI!{T?J!sJ0!{T<s!{T[L!{T&t!{T,!tA&H!{TJN!{TQ!y~$I!z:6J!z:DL!z:=!sl+K!slDM!sl:!z~JP!z~&N!z~9!vs$!sG$L!z~MF!z~3L!xl&M!z~'u!z~[P!z~+N!sz&N!z~%v!z~DN!z~JM!z~?N!sJ0!z~<u!z~[P!z~&v!z~,!tA&L!z~JR!z~VM!y|DP!y|:f!$-}R2Pp+02O!#~Z$2NO!#~Z%!s0%U!s0'!wx,?!#kK$l7S5w!#BX%Pg01m@S5x!u%&!+'1'sQ1tO1g01nNS5yQ1C!t4&OO1O2g01ofS5z!s=2O7!|{$!t&-21>S5{!t&']Q1uQ!ss&T!s\+Q!sn&T!sn?2JS5|!sn7U!sn4U!sn1g023VS5}!ss'!$C6'!vt&1S!v@&OO1O6!sW%4gS5~!sW'!sN$!sJ-!#oL$266S60!sG83!sG%7PS61!x=PQ!to%!sp,<g028cS62!sT$!w1,!vK,!ue,!s]-5!zc'O!#E@LU!#4j%S!#4j8Kp+02R!ts$!#4jLK!#4j2Q!~X&R!#4j%63!#4jZU!#4j'S!sz&SO1O2S64!#4jCS!#4jIR!#4j>S!sJ0!#4j:63!#4jZ!uV$jQ64!#4j+!tA&Q!#4jIW!#4jP!|{'RQ!~j;Q!~e/Q!}$/!s8,!}p2SQ!~[>R!~[4R!si9!~V=R!~V4!si/!~Q'S!~Q<R!~Q&Q!~L+S!~'/R!~L&Q!~G%!sB4!xG$!~BR!u_$!tN/<Q!~=1R!~=+R!~=+R!~=+R!~=4!vK/T!w6?S!w64S!w66T!w6?S!w64S!w66T!w6<S!w64T!vr/S!w61!sB4!w6W!tt$T!sk-!w63S!w6+S!w6+S!w6+S!w61!#6KIY!#6K%W!#6K8!s'$V!tl$!#6KLO!#6K2U!#49%V!#6K&5!#6KZY!#6K'W!sz&W!#6K$6!#6KCW!#6KIV!#6K>W!sJ0O!#6K:5!#6KZY!#6K%6!#6K+!tA&UO!#6KH[!#6KXV!}F?U!}F4U!}F6W!}F?V!}F4V!}F6W!}F<V!}F4W!}&/V!}F1!sB4!}FW!y}'!sk+!}F3V!}F+V!}F+V!}F+V!}F2!vI/X!vI?W!vI4W!vI6X!vI<W!vI4X!v,/W!vI1!sB4!vIWY!t`%!sk,!vI3W!vI+W!vI+W!vI+W!vI/!#4gI]!#4g%[!#4g8!tD$!}i$Y!#4gLS!#4g2Y!~U&Z!#4g&7!#4gZ]!#4g'[!sz&[!#4g$8!#4gC[!#4gIZ!#4g>[!sJ0!#4g;7!#4gZ]!#4g%8!#4g+!tA&Y!#4gI_!#4gXZ!|Y?Y!|Y4Y!|Y6[!|Y<Z!|Y4[!|=/Z!|Y1!sB4!|YW\!t`%!sk,!|Y3Z!|Y+Z!|Y+Z!|Y+Z!|Y0!u\/\!u\<[!u\4\!u@/[!u\1!sB4!u\W]!t`%!sk,!u\3[!u\+[!u\+[!u\+[!u\,!#35Ia!#35%_!#358Wp+02^!th$!#35LW!#352]!|{&^!#35&9!#35Za!#35'_!sz&_!#35$:!#35C_!#35I^!#35>_!sJ0!#35;9!#35Za!#35%:!#35+!tA&]!#35Ic!#35P!{l'^!{l<]!{l4_!{P/^!{l1!sB4!{lW`!sp$!sk-!{l3^!{l+^!{l+^!{l+^!{l-!u-/`!tj/_!u-1!sB4!u-Wa!sp$!sk-!u-3_!u-+_!u-+_!u-+_!u-'!}rJe!}r&c!}r9[p+02b!tf$!}rM[!}r3a!{`&b!}r';!}r[e!}r+!$sx%2c!}r%<!}rDc!}rJb!}r?c!sJ0!}r<;!}r[e!}r&<!}r,!tA&a!}rJg!}rQ!{>'b!zz/a!{>1c!sB/b!{>Z!uB%!sk-!{>3b!{>+b!{>+b!{>+b!{>+!te+d!te/c!teZe!sp$!sk-!te3c!te+c!te+c!te+c!te%!|{Ji!|{&g!|{9_p+02f!td$!|{M_!|{3!${}%2f!|{'=!|{[i!|{+!$re%2g!|{%>!|{Dg!|{Jf!|{?g!sJ0!|{<=!|{[i!|{&>!|{,!tA&e!|{Jk!|{P!zu%f!zu/e!zuZ!w'%!sk&f!zu6f!zu+f!zu+f!zu+f!zu&!tGUi!tL$!xT-!tG3!$sb'2!$sb'2!$sb'!sX$5!|<Jm!|<&k!|<9cp+02j!tb$!|<Mc!|<3!$z'%2j!|<'?!|<[m!|<+!$rT%2k!|<%@!|<Dk!|<Jj!|<?k!sJ0!|<<?!|<[m!|<&@!|<,!tA&i!|<Jo!|<Q!zWQk!us$!vo&i!zW$1Vg02:3S6A!t{&Q1!%uW&!s6+Q5dg02;HS6B!t1@!t#&jO1O8p+02l!si%!vg$!#~0$kQ2h!sW'O2S6CQ1EO!#~76m!$?'@!|]1k!|]+k!|]+k!|]+k!|]M31!|]&o!|]9gp+02n!tn$!|]Mg!|]3!$z;%2n!|]'D!|]Z31!|]+!$t:&o!|]%E!|]Do!|]Jn!|]?o!sJ0!|]<D!|]Z!uV%jQ6E!|],!tA&m!|]I33!|]M!sJ%f0Q!{q%m!{q2n!{q'Q!{lIm!{l'o!sd%!{l-nQ!{_<30!$GdB!t`,o!t`Rn!t`&30!sd%!t`-o!t`>1!$@V>!}?1o!}?+o!}?+o!}?+o!}?N5!}?%33!}?9kp+032!tl$!}?Mk!}?23!$|[%32!}?'F!}?[5!}?'33!sz&!&6l$6G!}?C!sO$!}?F32!}?>33!sJ0!}?<F!}?[5!}?&G!}?+!tA'1!}?J7!}?U!{P+31!{PQ31!{P'3!v4%!{P,32!{P>4!$I$B!tNK2!tN'4!vH%!tN-3!tN>!$y]<!|v133!|v'!s0%U!s0'!yh,!|vK9!|v&7!|v9op+036!tj$!|vMo!|v35!zd&6!|v'!%YZZ39!|v+7!sz&7!|v%!%YZC!sO$!|vG6!|v?7!sJ0!|v<!%YZZ!uV%jQ6!%YZ+!tA'5!|vJ;!#;7U!{>L4!{>'!y%'!{>,6!{>>8!$JPD37!sf>!$wk:!{|27!{|+7!{|+7!{|+7!{|N=!{|&;!{|8!#3\$:!th$!{|L!}V%!{|/9!yj&:!{|'J!{|[=!{|+;!sz&;!{|%K!{|D;!{|J:!{|?;!sJ0!{|<J!{|[=!{|&K!{|,!tA&9!{|J?!{|W!zV$9!zV><!zVI:!zV+:!zV+:!zV+:O1O5f0!sZ2;!sZ+;!sZ+;!sZ+;O!'K[&!%:'$!$>l+3<O1O2Q5@Q1]!%BN,2S6L!xR,C!$0'-!sX'!%Bz7!#zi+!sM'W!sM2g02<XS6Mg02=lS6N!tp&<O1O1Q!s5%!sW&1S6O!t'/1lQ3rg02?KS6PQ1Cg02?kS6Q!sh/O2O1S6Rg02ALS6S!sA/S6TO2!sk%Q!sf$Q!sa%!t<'O2S6UO1S6VQ!s_%!s?/!|v'WQ1XQ!so%WQ6VQ6R!y,'O!#m5K3B!#34%@!#3488p+03?p+03>!#34L8!#342!$yH%3?!#34&!%a3Z3B!#34'!$qe%3@!v3%!%a3C!sO$!#34F?!#34>@!sJ0!#34;!%a3Z!uV%jQ6!%a3+!tA'>!#34ID!#YzO!}:5>!|9$!}$=?!}$I?!}$9Q6MQ!|v+?!|v%!|g5!{z0!sO'!|]%ZQ!|X+!s<$S6[O2Q!{z2[!{z,Z!{z0!uH8@!uHI@!uHF@!uHK@!uH,\!uH,!s<$S6]!uH5]!uH,\O!~BSF!~B&D!~B9<p+03Cp+03B!~BM<!~B3!${1%3C!~B'!%OwZ3F!~B+!$sx%3D!~B%!%OwC!sO$!~BGC!~B?D!sJ0O!~B;!%OwZ!uV%jQ6!%Ow+!tA'BO!~BIH!~B]!{X$B!{XIC!{XFC!{XKC!{X,`!{X,!&gO$6a!{X5a!{X,`!}x>U!y6+!twBD!twKD!tw,b!tw,!s<$S6c!tw5c!tw,b!}ORJ!}O&H!}O9@p+03Gp+03F!}OM@!}O3!$|Q%3!,kX&6d!}O[J!}O+!$us%3!,kW$6e!}ODH!}OJG!}O?H!sJ0!}O<d!}O[J!}O&e!}O,!tA&F!}OJL!}O]!wr%!{/FG!{/KG!{/,f!{/,!s<$S6g!{/5g!{/,f!|~2!tN/H!tNKH!tN,h!tN,!s<$S6i!tN5i!tN,h!|UPN!|U&L!|U9Dp+03K!xO$!|UMD!|U3!$}R%3!,Zn&6j!|U[N!|U+!$wJ%3!,Zw$6k!|UDL!|UJK!|U?L!sJ0!|U<j!|U[!,[-%6k!|U,!tA&J!|UJ!,[7Q!z^1J!z^KK!z^,l!z^,!s<$S6m!z^5m!z^,lO!#:+1!t/8L!t/,n!t/,!-8V$6o!t/5o!t/,n!{eNR!{e&P!{e9Hp+03!s0$N!{eMH!{e3!$~9%3!,Op&6p!{e[R!{e+!&{7%3!,Oy$6q!{eDP!{eJO!{e?P!sJ0!{e<p!{e[!,P0%6q!{e,!tA&N!{eJ!,P9W!z?7N!z?'!z<,!s9&!z93!sE'O!sE&!zE%!sx5!sF&!xs%!sf6P!sfBP!sf,!{DJV!{D&T!{D9Lp+03S!w>$!{DML!{D3!'%]%3!,E,&6r!{D[V!{D+T!sz&!,E6$6s!{DDT!{DJS!{D?T!sJ0!{D<r!{D[!,EE%6s!{D,!tA&R!{DJ!,ENQ!yv1R!yvBS!yv,g02BoS6t!#BB,S!wV+!s5$!$]\%3V!$zj;f0!$zZ-3!$k?%i2I1z!tr$IfrQ6LfEO6!st,U!${`<6L!su0!tX$O7Q!tr0T!t7+!tr0W!$m91!th,!sW$!$l>%!tc&o!#OB+fB!tj/!$n#4!sN'!st0U!tg7U!t6+!tg0!$jl2!tg,!sW$W!tg0l!#FZ+f?!tg/!$n}4W!tg2!tM,O7g02CK!zuC!&av2!{&&,2HH!}A%!#4l%E!sD$!yj$!sN&!-Fs&2BO1S6uO2S6vO2S6wO2S6x!sa-Xp,1SO2S6y!s5$lp,1S!&KK;!s+%2b!~D&!s$0S6zO2Q!t4%{O2S6|!t4'[Q1X!yg+!{_%1l!yx,6L!s^&O2S6}!ti/!xX+!s[,{!s[7~!s[1|!s[3!w]'!#k\%!#Ka'2!sj,70!sj0!#4Z&O2S71Q1WQ5D!uQ%7!sS$3!sS1m!sS,4!tB&!s:'!vi&2;O1S75O1S76O2S77!st&8O2S79!st/g02DdS7:!xu$!u;-!s8+Q6WO2S7;!u0+<!sb/F0S7=!sb+S7>!wE$lQ!s;+!{q&6O!ut0?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7!&jH%6xQ7F!#;>I!&dC%3!&dC83!}^$[p+03!&dCL3!&dC23!&dC%3!&dC&7G!#;>Z!&dC'3!&dC%3!&dC$7H!#;>C!&dCI3!&dC>3\!sJ0!#;>:7G!#;>Z!&dC%7H!#;>+!tA&!&dCI3!&dCP!yA%1VQ6|Q7E!yJJ!&ak%3!&ak83!we$_!uD$!yJM!&ak23!&ak%3!&ak&7I!yJ[!&ak'3!&ak%3!&ak$7J!yJD!&akI3!&ak>3`!sJ0!yJ<I!yJ[!&ak%7J!yJ,!tA&!&akI3!&akP!yA%1VQ6}Q7D!yJJf!yJ&d!yJ9\p+03c!uD$!yJM\!yJ3b!w8&!+y_&7K!yJ[f!yJ+d!sz&!+yh$7L!yJDd!yJJc!yJ?d!sJ0!yJ<K!yJ[!+yw%7L!yJ,!tA&b!yJJ!+z$P!yA%1VQ6~Q7C!yJJj!yJ&h!yJ9`p+03g!uD$!yJM`!yJ3f!w8&!+q3&7M!yJ[j!yJ+!x4'!+q<$7N!yJDh!yJJg!yJ?h!sJ0!yJ<M!yJ[!+qK%7N!yJ,!tA&f!yJJ!+qTP!yA%1VQ70Q7B!yJJn!yJ&l!yJ9!u+$k!uD$!yJMd!yJ3j!w8&!+iP&7O!yJ[n!yJ+l!sz&!+iY$7P!yJDl!yJJk!yJ?l!sJ0!yJ<O!yJ[!+ih%7P!yJ,!tA&j!yJI40!yJP!yA%1VQ73Q7A!yJI42!yJ%40!yJ9!w4$o!uD$!yJMh!yJ3n!w8&!+bT&7Q!yJZ42!yJ'40!sz%40!yJ%R!yJC!sO$!yJGo!yJ>40!sJ0!yJ<Q!yJZ!uV%jQ7R!yJ+!tA'n!yJJ4!yJQ!yA$1VQ79Q7@!yJJ6!yJ&4!yJ9lp+043!uD$!yJMl!yJ242!w8&3!yJ'S!yJ[6!yJ+!&K>%44!yJ%T!yJD4!yJI43!yJ?4!sJ0!yJ<S!yJ[6!yJ&T!yJ,!tA&2!yJJ8!yJQ!yA$1VQ7<Q7?!yJJ:!yJ&8!yJ840p+047!uD$!yJL40!yJ3!&Oj%47!yJ'U!yJ[:!yJ+!&Fr%48!yJ%V!yJD8!yJJ7!yJ?8!sJ0!yJ<U!yJ[:!yJ&V!yJ,!tA&6!yJJ<!yJQ<Q7?g02G;!tuC!#b2D!#aL$!sN%O2S7WQ1W!s6'Q1K!-qR$7XO2S7YO2p+02B!%qDQ4;!vB$!#gj$49!$MB&!s0%U!s0'!x]%9!&px&!#e?&4;!%eNG4:O1O!%eN/!s8%!%V304;!%Vv=!si1T!si>!%Ix;!si1U!si3}!si+!%>T9!sT$!%>T/4;!sI$!sE-!%44+!sB5!zz$!$y\P4<!t`%!sk,!%%514!$Ro'4!$Ro'4!$Ro'!sX$!%peU4!&Ic%4!&Ic846p+04=!tn$!#4pL!&Ic24!&Ic%4!&Ic&7!&}BZ4!&Ic'4!$OA%4!&Ic$7!&}BC4!&IcI4!&Ic>4>!sJ0!#4p;!&}BZ!uV%jQ7!&}B+!tA'!&IcI4!&IcQ!|]'=!~=I<!~=4<!}R6>!~=?=!~=4=!si9!~===!~=4=!~=6>!~=<=!~=4>!}y/=!~=1!sB4!~=W?!t`%!sk,!~=3=!~=+=!~=+=!~=+=O!%pe=4?!w6?>!w64>!w66?!w6?>!w64>!w66?!w6<>!w64?!vr/>!w61!sB4!w6W@!t`%!sk,!w63>!w6+>!w6+>!w6+>O!%peU4!&OU%4!&OU84:p+04A!tl$!#6KL!&OU24!$\n%4!&OU&7!''@Z4!&OU'4!$SJ%4!&OU$7!''@C4!&OUI4!&OU>4B!sJ0O!#6K:!''@Z!uV%jQ7!''@+!tA'!&OUI4F!#6KXA!}F?@!}F4@!}F6B!}F?A!}F4A!}F6B!}F<A!}F4B!}&/A!}F1!sB4!}FWC!t`%!sk,!}F3A!}F+A!}F+A!}F+AO!%pe;4C!vI?B!vI4B!vI6C!vI<B!vI4C!v,/B!vI1!sB4!vIWD!t`%!sk,!vI3B!vI+B!vI+B!vI+BO!%peS4!&T5%4!&T584>p+04E!tj$!#4gL!&T524!$_;%4!&T5&7!$`7Z4!&T5'4!$Vb%4!&T5$7!$`7C4!&T5I4!&T5>4F!sJ0!#4g;!$`7Z!uV%jQ7!$`7+!tA'!&T5I4J!#4gXE!|Y?D!|Y4D!|Y6F!|Y<E!|Y4F!|=/E!|Y1!sB4!|YWG!t`%!sk,!|Y3E!|Y+E!|Y+E!|Y+EO!%pe94G!u\<F!u\4G!u@/F!u\1!sB4!u\WH!t`%!sk,!u\3F!u\+F!u\+F!u\+FO!%peQ4!&Wn%4!&Wn84Bp+04!zE$!&WnL4!&Wn24!$`y%4!&Wn&7`!#35Z!&Wn'4!$YB%4!&Wn$7a!#35C!&WnI4!&Wn>4J!sJ0!#35;`!#35Z!&Wn%7a!#35+!tA&!&WnI4!&WnQ!{l'I!{l<H!{l4J!{P/I!{l1!sB4!{lWK!sp$!sk-!{l3I!{l+I!{l+I!{l+IO!%pe74K!tj/J!u-1!sB4!u-WL!sp$!sk-!u-3J!u-+J!u-+J!u-+JO!%peO4!&Zb%4!&Zb84!ta$!sG$!&ZbL4!&Zb24!$b>%4!&Zb&7b!}r[!&Zb'4!$[O%4!&Zb$7c!}rD!&ZbI4!&Zb>4N!sJ0!}r<b!}r[!&Zb%7c!}r,!tA&!&ZbI4!&ZbQ!{>'M!zz/L!{>1N!sB/M!{>ZO!w{&!sk+!{>3M!{>+M!{>+M!{>+MO!%pe24O!te/N!teZP!sp$!sk-!te3!&\U'4!&\U'4!&\U'!sX$!%peK4!+_e%4!+_e84Jp+04Q!td$!|{M!+_e24!$cT%4!+_e&7!$vfZ4!+_e'4!$]-%4!+_e$7!$vfC4!+_eI4!+_e>4R!sJ0!|{<!$vfZ!uV%jQ7!$vf+!tA'!+_eI4!+_eP!zu%Q!zu/P!zuZS!w\&h!xX'!zu3Q!zu+Q!zu+Q!zu+QO!%peY4!sy$S!xT-!tG3!&T~'4!&T~'4!&T~'!sX$!%IwI4X!|<&V!|<9Np+04!t,$T!|<MN!|<3!$dL%4U!|<'f!|<[X!|<+V!sz&V!|<%g!|<DV!|<JU!|<?V!sJ0!|<<f!|<[X!|<&g!|<,!tA&T!|<JZ!|<Q!zWQV!us$!vo&T!%pe%!%gm$4VO!%gm/!s6&!%SyK!y3$8p+04W!sd%!v]$5e!s3$!%Ka<4X!%pNM4!&On'4!&On'4!&On'!y8$!|FK\!|F&Z!|F9Rp+04Y!tn$!|FMR!|F3X!z4&Y!|F'h!|F[\!|F+!$[L%4Z!|F%i!|FDZ!|FJY!|F?Z!sJ0!|F<h!|F[\!|F&i!|F,!tA&X!|FJ^!|FM!sJ%!%pN&4X!{_2Y!{_RX!{_'!xZ&!{_-Y!{_>[!%pNK4Z!t`RY!t`'[!sd%!t`-Z!t`>\!%pNK4!&M1'4!&M1'4!&M1'!z1$!}?K`!}?&^!}?9Vp+04]!tl$!}?MV!}?3!$cm%4]!}?'!%2-Z4`!}?+!$_A%4^!}?%!%2-C!sO$!}?G]!}??^!sJ0!}?<!%2-Z!uV%jQ7!%2-+!tA'\!}?Jb!}?U!{P,\!{PR\!{P'^!v4%!{P-]!{P>_!%pNi!yg$!tN$_!vH%!tN-^!tN>`!%pNI4!&K]'4!&K]'4!&K]'!yh$!|vKd!|v&b!|v9!ys$a!tj$!|vMZ!|v3!$gA%4a!|v'l!|v[d!|v+!$bm%4b!|v%m!|vDb!|vJa!|v?b!sJ0!|v<l!|v[d!|v&m!|v,!tA&`!|vJf!#;7U!{>L_!{>'!y%'!{>,a!{>>c!%pND4b!sf>d!%hvG4!&J;'4!&J;'4!&J;'!xn$!{|Kh!{|&f!{|9^p+04!u+$d!{|M^!{|3!$is%4e!{|'n!{|[h!{|+!$eG%4f!{|%o!{|Df!{|Je!{|?f!sJ0!{|<n!{|[h!{|&o!{|,!tA&d!{|Jj!{|W!xP%!zV>g!zVI!+Cs'4!+Cs'4!+Cs'!xm$5g02HQS7p!v5C!$L'=Q1}g02IfS7qg02JQS7rQ1}Q20O!,'@$K!09Z$7s!,%z$7tg02JiS7ug02KNS7vQ1CQ7rQ3rQ1[g02KmS7wQ1}Q7s!+m0$Q7sO2S7xQ20Q1p!s:&!sr%yO<!+u_3!+p6Ph!t/,zQ4r!+u:&!t+${!+p9%!+p6;7t!+p6&O4O>Q5e!v_%g02LOS7|!sp$Cg02LlS7}Q3g!vI%MHQ1E!w'%2sp!w01O6S7~!,8^/1XO4S80O4S81O3g02NZS82!sF&81O3!y8%1VQ1!&|3+g02O7S83Q1<f0O2S84!wS%84Q77!~S$85f4f1f2f!,FL$86O2i2J2Hx!zM$J!s+$!{1$85!z90j!z91!sQ$!z9$!yZb~Q7qQ7rQ1~!yP/1^O1S87!wV%88Q7uQ!yF1Q7wQ1~Q87!y,&87O2!y>&!y3k!sy$4rQ!x}E88!x}8Q!xx'Q!xs&~Q7~Q!xA%9O3Q!x<,9!x<1!%3A+!x-/;!x-%:f6f1Q86!#3G%!wx/:!wx0l!wx:g02Oa!wn3HPO4!%8G$p,1SO2g02Q3!sK=!%6A,g02RH!sP87>g02S[!sl9!%9]%g02TnS8!$SM$O1!ud&!s5'!,g|%g02V=!smCWPS8<!sm1<!sm4X^!zkSp,2HFO:!+cs'!&Mf+!%<a49!#:z%!s$$S8=O2S8>Q8=O2!sT4!s%5;!sc/!sk,?O1S8@O!%9L$!skD!s%$75!sq7!s$%Q8>!v%&Z3Q1E!u~/!#4B3p,2HLO8!yh$CQ1op,1S!}H&AQ1XO3g02[I!slS!%<X,!sq$B!sq'\b!sqL[!%>118Cg02^9!sfQ!%=I,p+04k!0V]:p+057!&+l+=!#=x$58!0MA&p!0MX$8DO2Q1P!|M$!#@m/!sU2!0T<%8E!sU$!ye,jO2S8FO1S8G!sd=5?!sd&HO2Q!&LR$!t27KQ5:O1S8I!sT&J!ti&!$bA%!#Aj%!#ErH5;!#Er$59!#Er751!tH$!vC%!#ErJ51!#Er15!&?D%58!#Er%8!%1cZ5;!#Er&5!&8>%59!y:%!%1cC5!}v'!#ErA58!#Er=59!sJ0!#Er:8!%1cZ!uV%jQ8!%1c+!tA'7!#ErH5=!#lIO!yw/:Q!{LB;Q!{>$!{%7;Q!zs9;Q!z];!sg2<!t&=<!t&:<!t&9!{_J?!{_&=!{_95!t0$!u9$!{_M5!{_3!&?#%5<!{_'!%3xZ5?!{_+=!sz&=!{_%!%3xC!sO$!{_G<!{_?=!sJ0!{_<!%3xZ!uV%jQ8!%3x+!tA';!{_JA!{_\>!z:=?!z::?!z::!se2@!se:@!se7!zwJ!-;Y%5A!zw99!t-$!tr$!zwM9!zw3?!xe&!-;e&8!%5MZ5!-;e'5!-;e%5!-;e$8!%5MC5!-;eI5!-;e>5A!sJ0!zw<!%5MZ!uV%jQ8P!zw,!tA&?!zwJE!zw\B!yu:C!yu7g02_NS8Q!$8u$5Bp,1Sg02`\S8Rg02alS8S!+Ly-5!+-Z$,1SO6S8TQ1~Q2<Q20Q1S!u[,3=Q4;Q1?Q!,sF$7vO2S8UO1S8Vg02c:S8WQ8UQ8RQ1~!|/$!sT%1CO1Q8WQ1CQ!t$$!w_$<!,G?'5B!%^9&2<O2S8X!tE0O5!%a}%!s8%BO1!s3$!sb'DQ!sV$f0O5!vU$If0!wT$p+056O6!sO,C!sO%!wq%5Q!v8+D!tH$8RQ!v-2C!v-/Y!ta$j!s+$!xc$C!v-%?Q4;Q8VQ!un+20!un:Y!sA&!un/D!%a%'jO2S8Z!t,0!tr/E!tr:D!tr/[Q1vQ26!sk$!{r$!&7{%@!tr31v!tr:[!sA&!tr/E!wb+6O2S8\!t,0O5g02c!~M$F!|I+!t~$+03AO5!sm,F!ua+eO2S8]Q20!#Ik+5g02e0!sP&!$TA;5!+-A%YO7!s~,G!~|$!#KL'!#Mk&25O1S8^O1O1S8_O2S8`!u/$g!sq,!tF&f?!#XA_!$vZ%1}!#XI&!s7+O!#XN'3O1!#]4$8a!#XK9!s['!sS&!#^\%!,ym'8b!#_1%7x!#X]h!t%-cQ4rQ7z!#XeCa!#Xe+!ua'}Q1sQ20O1S8!/7-$Q7sQ5?O2S8e!u_:!u<&Q8dQ5?!u^&5?!#66$!uM_!#a--!sv$!uECe!#[+,@g02gT!#Zw&!'yG&2ha!#`q?8fQ80O4!s]'}Q!s7&O2g02j:!#<Y%!-;s&g02j\S8gQ1HQ1C!sC13!#=0+!-<J'2!s:,!$YH&Q2QQ!sg2C!sg+!#?2GQ!#?2%OQ2NO5S8h!#?5-QQ1=!#>g$f3!#>W'!-2i%5!$Nk$8iO2S8j!0{s<2!s8-!s%-!,<[$!s$;S8!0|>%8l!1,{<1!t71!s/%`!s{?m!s{&nn010!s#$20!#kb$!#AZ88!$'FZ5Q!#A&'O!vM&O!vM%!#pPC!sO$1!#A&EN!#A&>O!sJ0!#?3&S8p!#A,3!$'IZ!uY%jQ8!#pS+!tD'M!#A,,S8q!#A0>S!#A04S8r!#A3;1!{Q0!&;V%3S8sg02k?S8!#>S$!,[k%5!0^s&S8u!s>$H!,\3%!sY$vi2K4hc3!t'%KQ!sb&X!sP+Q1of0!,\z%XO3!#?0$!#7-&XO2S8w!t6,f0O6!%PM'gO6!si%!s8$!t>&x!#@A$p+03iQ!#@<-O!,GI$5K!,h1$8yQ1w!#@I'Kp+03k!,h`$!#@G,N!sZ&J!-CB+XO5g02k]S8zg02l>S8{g02mLS8|!t7'g02nXS8}!x+$g02obS8~!vm$rQ1!+I^$!s0$Q8F!s9'!%?K%!s=%!#<B'!sC%+05L!s1,M!sK&!~{+!sA,K!sA'd!sA+uQ1C!zX$!s$2g030?S90!s0$1LS91g032US92O4S93O3S94g033_S95g034mS96!1C90!s%[8dO1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO1S9HO1S9IO1S9JO1S9KO1S9LO1S9MO1S9N!#C#%!u?8!sI%OO1S9PO1S9QO1S9RO1S9SO1S9TO1S9UO4S9VQ2rQ8{Q95Q9N!#Hu%!sx%!sK%WO1S9XO4S9Y!sP%g036;S9ZQ2ig037IS9[Q9Xg038;S9\Q1XO1O4S9]!s~'!sO&9Ig03:;S9^Q1!18#$3O1O1Q9XO2S9_Q!sa-`!t7+;IS9ag03<WS9bQ9XQ2=Q5;O3S9cQ9b!u#$6!s7&dO2S9e!uC-!sS$1w!t#/f!tb-WQ9[!sB'!sJ/g!v-0!#Hu$!v-&!v%$hO1S9iO4S9jQ2uQ8{O1O3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qg03=cS9r!}q+!#F{-NO1!s0,f9!#3X&!sB,!#3_'!#7I&f0!#3^&g03?3S9s!&3B15!&;a%S9tO1S9u!&$o%3rQ9!/27$9vQ9sQ6UO1S9!,t]&6VO2S9xQ4U!#kR19yQ74Q!-$;'8BO2S9z!#6z'000S9{Q4Up!#lw'9|Q6y!sX-AO2S9}!sX1~!-'&%6uO2S:0!-'&+6!-qB$!s1$v!#R_&!s\&:1!-'&/6u!-'&3:2!-'&/!sh0!sF$3!,v$<!,ut-!,v4-Up+05!-&|$S:!&+H$X!s9$O2Q!-'J05[!-'J6:5!-'J'5!-&r&S:6!s_&!s>+!-'J65!/x]+!sy17Q!,w[A!#I1?gQ4j!,{k+!,{#A:8!zB+f0!z:%1!s>$9f!{&'_O1O!,qy$;i2L!,~v$9!sr%Li2M!s7&!s}%Mi2N!s7&!-#b$Ni2O8!,rd$0!#Gq$Oi2P!s8'!s}%Pi2Q!s8'!,vh$Qi2R!s8'!-%`$Ri2S!s8'!-%a$Si2T!s8'!-%b$Ti2U!s8'!-%c$Ui2V!s8'!u$%Vi2W!s8'!u%%Wi2X!s8'!u&%Xi2Y!s8&1!u&%Yi2Z5cstr!s5%Zi2[4cstr!s4$[Q!,8t&!~1%\Q1]Q5@Q1pQ3r!#Lg$::O2S:;O2S:<O2g03?XS:=!s[-:<Q7qQ1!&3t&!#Gt-:!&2=$!sQ-O2S:?!#b5$!sC3!tK/!{9%@O2S:AO2S:B!tH$@;S:CQ:>Q:?!s+$Bg03@dS:D!s4$>Q4;p-0Q:>O2O3Q7!#A[$!-%8$Cf0!$#_&[!s=%g03AJS:EQ1[!$,2$O1i2\1y!sM$\!sS%S:F!#5b6!#Ak&!u_,Q:<Q:Ag03AhS:G!tF'!s%/\!tR0!s19\!sS&!t,$g03BNS:H!t|+C1S:IQ1\!t|&4O2i2]1m!sc$]i2^1n!s1$^S:JQ1]Q1]!tu']O2S:KQ:;Q:@Q!tl85@!tlE!sJ$!tl+Q!tg'Q:IQ5@!tb,!t]%!tX'L!x:%Q7yQ::Q1pg03CUS:M!#S>%!s%%3!#SD$!tD87v!t>&3rf0O!#Ga&HS:N!$/d,S:OOBOBS:PO<O6Q9uQ9vQ9wQ9xQ9yQ9{Q9|Q9~Q:0Q:1Q:2Q!#6iU:4Q:5!#8g%!zU%!-<k,:@!#8g':A!#5f2!-<k0:@!#8g4!-<k0!sh0!sF$T!#7K+!#6s&S:U!#7K/X!#7K9Z!#7K9Vp-0p-0!xy62rQ4[g03D:S:Wg03DfS:X!z?%EOS:Y!sM$uO2Q!s<$Q!s7&!#VO$O2S:Z!s9'tO2S:[O3S:\O3g03F8S:!zH$^!t2%Q!s/]!#9S$!#H92S:_!-+w+3FdS:`!tp$!s+$!->9$3O2S:af6!s;&!#Yu%f6!sE&6O2S:bO4O4f1Q!sd/!sO35O2S:cO4S:df2!t004O2S:ef6!sY'O4O4O4S:f!-3{`f!wa$bO2S:!#;h$q!--\&:h!-3U+!t$8g03GBS:i!-5A[!tJ%sO2S:j!#\m%6!zA$kO3S:lQ4u!sJ':O2S:m!#=R'!t&E:m!$@#&!wA$nO3S:oQ4uQ:j!-57&7S:p!uXFfS:q!uXVq!t;$!u%'S:rg03HJS:s!s[7f8O6O7S:t!t^BQ!tY^!un'S:uQ!tT:9!tT%v!tTD!xab!#Lz&2S:w!#bU&;O2S:xO3S:y!vX2z!t#A!xE&w!xE-{!u7w!tf&j!zCH!z{%!tc0|!tcC!-9DE!sw+S:}!suag!-:;3`O1O3S:~!t0';0!zK}!xu&7O2S;1!t?+2!saA;1!sa$g!vr,;3!tq+!tZ^!-Fv';4!vSH!-BN';5O7S;6O8O8O8S;7!s/%!s$%!#J~@i2_4__x!#?Y$_i2`4__x!#R>$`i2a4__x4!s4$ai2b4__x!#]y$bi2c4__x6!s4$ci2d4__p!-Mg$di2e4__p!sz%e!#<t;!#LB$3!#_Q$;8!$Bl'f5Q6zO2f6O!&S}%f6Q76O2f5O2O2S;9!#HU'f!w}$:f8O2S;;Q1VQ;:f:O2S;<!st/!~0$;=f9!sw+9!#73$;>!sz'?!sV,6!sV&@!sV06zO2S;Af6!sV%B!#AA$!tO%CQ1[f7Q1!2#-/!tU$DQ1Wf!tn$!sA/9O2S;EQ1[f9!/F0&;F!#@J-!s+P12:!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$ef0Q6{Q78!#wB,1S!#A~+p+05`p+05!$n?%5aO1fEfIp!-2C%23p!&/\&7p+05Jp+05Qp+05RO!-G?$!-Gi$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yi2f!#OU&!#QG$fi2g!s8'!#QG$g!s+$Z!s+$[O4O3O6O8Q2HQ3n!,Y0$;GQ;G!#kd&?Q;GO1S;Hg03HnS;I!#[b%P!#ky$g03J4S;JQ!#eM$RQ!#eHaM!s1,NQ!#eH-O!#en5!#k]+!#eH<Q90O3Q91Q92O4S;KQ9NO2S;!1@a$O1Q20O4Q3pQ;Gf0O2S;M!#n1%Cg03K>S;Nf0O1Q;JQ;KQ9UO2O3O2i2h2bs!}j$hO2eQ!#hQ+Q93Q9VO4eQ8zQ8{Q94Q9YQ9pQ!#_:-!$&r&K!s'$f;!#_0$!s3$!~K+!u\$!#^~+!#L3}:6Q:7Q:8Q:9!$+v$\!#Xp&!s+$!z^r!s+$!z:&!#\y%KQ:<O2Q:=!s3'!#V=-!s:$O2S;OQ1[!sT,S;P!#3,$!s>/AO2S;QO2Q:CQ;OQ;P!s+$QQ:D!s/$O!#Uf%;O!#UfA:F!wd,!#P}$!tT&!#U,$Q!#Pf~!wY%QQ:RQ:SQ:TQ:UQ:VQ!-W_X!#?UDs!sH+!#;Y$!#_HA;RQ1CQ5!1tG&1O2S;S!#7T+2O2Q1[f!-Tx$!#Pr0!#_q%;T!yz%^p+05!w,$JO!#^S$!z+}!-cq$!#5L;!#5D-;HQ!#572Q;!1J_$!#31&!#3#+Q!~z1XO2S;UO3!#W:%!~w7Y!~w1]Q9o!~7~!~7%!yPY!y-+g03L;S;V!#F+X!#QP-;WO6S;X!yzEY!sd$w!#A'%!$'t%44!yd7Z!#4`%p+05HO!-]0-!#4e~!$bD%CQ;J!xE$!xh$[!s4'!#qZ%2S;\O3O1!xs4]!xs1`Q9np+04o!sz1_O2Q;\O3!se4`!se1eQ9m!yZ~!yZ+!y]6!#X6-2O2S;]f!$41'O4S;^!y|C!#QH]gQ:xO3S;_!#K_,!2Ei%2S;`!#VrM;`Q:k!-du%!#Js+aO7S;b!#Ko+!txV!tj&!t3'!-rS%6O2S;cO3!tpRx!tp&!-ks'!-fiC!#Kl$S;d!x+&!#I''0Q5;O2f1!#I$'1!#I$%e!#A7$fO2S;g!sV,1!#I[%hQ1lf2!#Am$!sa'2!-K}$4x!#8=/!#H5'S;if0p,!$E\$\p+045!#8<~!s+$!}[+!$i#&;!-NJ%1l!|j'NO2S;j!u@0Q;j!sL,[!-wB$2!#7h5e!}41fQ9l!#Ca/y!$-&$Q1Xf0!$0A6X!#CY,!$?{`q!#6\/!$=L;!tF'Q1XO3!$=W&Q1o!s9$!#po,5!|G$kO2S;lO2Q:=Q1XQ;l!#r$0XO2S;m!#iQ%;lO2S;n!#Be%!s<'!#s8/xO2S;oO2S;pO2S;q!#By%mQ;n!s+$qQ:D!s/$m!#By&m!#ByC!tW%Q8wQ;lQ;pQ!#pm^!#p$':KQ;kQ;o!#ou_!#oD-51Q3xQ!#o?M:NQ1wQ3x!#oE&xO2O<OBOBS;rO<O6!#n&%!vl%s!#n&+;oO2Q;q!#l=/;t!#mz/;o!#mz3;u!#mz/;p!#mz1;v!z\D!#ZZ]!zs+55!zx?!yl$4?O2!zu'!s+$F!s+$G!#CHO!1<$$O1Q1w!#CH>!#=P&!#CJ?f!~`1gQ9kQ8!#@;%Q;\!#=K8g!s[1!$0a'!#3B/!$R&,NO1!s0,f:!#3P&!sB,!#3W'!#R_&!#P9~!#P98!tJ&!$&0,!s+$!#P>~1o!uz-!#PC%!s80!#4]0!s?'O2S;wQ1[!sc2S;x!#4k%!sC3AO2S;y!#4\%wQ;x!s+$yQ:D!s/$w!#4\&w!#4\E!x>5!#|v&!tm,!#Pf~!#Pfu!~Y:!#e`I!#i5-9O1!#AA'S;zO7!#QE/!#JGB{!ve$!#Q3&0O2S;|Q1[f0!-zT$;}!#b$-!xt$~Q1[f!%%F&S<!#Jl0<1!{;+a!#`n$O!#Jq~!s+$!#QRd1j!#QREi!#5'AjO4eg03L_S<2!#4S$O2O6!s$1g03M@S<3!s_/!$?&%VQ9qO3O4S<4eQ<4g03NMS<5Q8{!t7,PQ;KO!sX+j!s/'!$?n'!$@C'!$@k'!$AV%Q!$BB+Y!t?,!$?z'!#~'%<6O3S<7!s4'8f0O4Q!t{+PQ;KQ<8O4S<9eQ<9g03OaS<:!vK$!$g:&SQ8DO2S<;!$x/=SQ8EO2S<<Q8GO3S<=!sG6HO2S<>Q2nO3S<?!sG6JO2S<@!$hK1S<A!sQ5!%$^%M!$TF$<BO2S<CQ1P!#3@&3S<D!s\<R!s\&!u#$F!s\&O!s\%GQ4!ss$!tz$IO2S<!tc$KO2fHQ<:Q<=Q<KfD!s1$?Q<Jf@!s1$AQ<If?!s1$DQ<Hp+05F!s4$GQ4Bp!$d%$N!$$r$!s$%!tk,!vu$Q!#gO'S!#gObN!s1,OQ!#gO-P!#gu5!~5&P!#gOL<LQ9!$V@'!u:+<!u:&<LQ96Q9OO1S<M!sL4>!sL1QO1S<!sr5@!sL1PO1S<O!sL4C!sL1RO1S<P!sL4F!sL1SO1S<!%ye&4!'z@$!$X1&<ReQ<Reg03P<S<SQ<L!wU%2r!$n`$g03QJS<TO2S<U!%B0%<TQ1pQ9NO4Q2rQ!s=0]Q<M!s=55?Q<!sT68IQ<O!sk6MQ<P!s=6RQ<QO4Q2uQ<U!wx1S<VO3S<WeQ<WQ<:Q1VQ6yQ1[!$Hh$!%85H!s%~!s%18?O1!s$?S<XO1S<Y!sLA!s$CS<ZO1S<[O2S<\O2S<]!y6$!#AC&8FO2S<^Q1[Q8FQ!sM%_O2S<`!sM&7W!v^$!}+&7sO2S<aO2S<b!sG'4Q1!,7_+!si&cO2S<d!t8/!#3k$2S<e!#k_%OQ1KQ!uY%fO2S<gO2S<h!sY3PO2S<i!sY&PQ!sQ%jO2S<k!u>0!~B%QO1O2S<lQ!$Cw'QO1!s[&mO2S<n!t-3NO2S<o!t-&N!$TJ&!wl+1!$d],!s%~!s%?2C!xSE!s$cS<pO2S<qO2S<r!vv1d!vv-s!#G6+QO1Q8@O2S<tO2S<u!#9-%vO2S<wO2S<xO2S<yO2S<zO2S<{O2S<|O2Q<:Q6yQ<\Q!$Tc4Q!t[$2S<}O1S<~!tP&3rQ<}!s>$=0!#F|q!$R7$\!$I|$=1!y+,\!$R74^!$R76=2!$Aj+!1Dp&S=3!s_&!s>+!$Aj7[!$Aj8=4!$'q%!#HNn!$8193O6S=5O7S=6!#H/+4!#axGdS=7!$,j&VQ;|f!wg$8Q;~!#`}3dS=9f0Q6{!#a$%24!#`{~!#`{/<~Q!yKt=1Q=2Q=3Q!wpu=5!#i[JkO3S=:Q4u!#MN/2BO1O3S=;!#MQ&=<O7S==Q!/OpHg!$xG+<[O2S=>!sn+?!y'K@!y'+f!|^%lf0Q!'d@+=AO2S=B!#N,$!t3%C!yG7Df0Q6y!yG~!yG9O4Q<:Q<`Q<|!s/$^Q<_!y[~!y[x!xRA!%Yy$=O2!#o?/Q=5!#Sj,!#`:Dg03RXS=E!yM'!%%@$jO2S=FO3S=G!#nM&!yLJH!#3Q+1WQ8=f0!#nH,XQ2hf1!t,&I!#mf5dS=Jf0Q6w!%Pf&28!#3h~!#3h~!#3h~!#3hGgQ4uQ!#3G'!y'K=GQ4rQ!#36'!xeKK!#330f0!'kN%Q1[Q=I!~~$!x[7L!'yB$8=!x^$O2S=M!xh~!xh:!#31%bQ<{Q<:Q7WQ<a!x|~!x|$Q=7Q=9f0Q7Y!%5b'!/Ri$!tb$!{T~!{T~!{T~!{TI!$Uq%X!%4Y'!#5aKg!%7W/!{\KN!{\4!tJ$2!#;[$7s!{[9Of0Q7W!xe~!xe=!{Q&dQ<z!{Q$4Q<c!{Q~!{Q2!$GO,+01`!#Dj~!#Dj~!#Dj~!#DjPnO3S=P!#861S=Q!{[+!#CtLR!#Ct676O2S=S!'|B&=TQ!#Cj8Uf0Q74!xL~!xL>!{9&hQ<y!s/$eQ<g!{9~!{91!#Vk$`!0'|$!$OU&Q!{?~!{?~!{?~!{?,;0!#79P!#L2%f!#7x'S=V!{9KW!{90[f0!0J:'[f!#\9$!{27X!+:=&!x>$O2S=Y!xH~!xH:!{;&kQ<x!s/$iQ<j!{;~!{;2Wp+05!,`K%5bO!%r]$5ap+05S!{B~!{B~!{B8!$_2;!$ru+Q!$q=D!$p]CQ!$nMCQ!$m7E!$l'D!$j<D!$hyC!$hLa;1Q4rQ!$h9+=Z!t?D!#3/8!#]{9:O6S=[!#D7F!$hL+=\!#3w,=V!$fJ-!$fPF!s+$_!s+$`!s+$!0>p$b!s+$c!#3p$!s+$ei2i4__p!$0q$i!yu?;8Q;9Q;;Q;<Q;?Q;BQ!$c{$9!$c{&f@Q1Wf8f:!#4\&9!#4\0!s+S!$BL'!s+$!$c[A!s+$i!#5[-aO2S=]!$cq<[!%-h'!&FW$5_!s\$fFfJp+01`p+024p+04!s'$8p!$Y0&R!#3W$!0++$!#6Q~!#6Q-nQ<w!s/$lQ<m!#3k~!#3k+!#3h~!#3h~!#3h~!#3h<!$r[,;4O8O8S=^!}fw!}URVQ;EQ1Wf9f7!$J2'Xf8O2S=_!}I~!}I$!$m~>!-20$!#=3$_!}=,!}3DSO!06@$!}-~!}-%p+05A!}3&rQ<v!s/$oQ<q!#@^~3Q=4Q!$]na!#pNES=`Q1CQ4w!#p;1S=a!$\e$_!w6$!$\e~!$\e/!vp~!vp^!0?eJ!#Ig-p!#Za+!wJDbQ!$h@&f1!s`$!wQ1c!wQ-G!wQ~!wQ0!{W&uQ4B!s/$sQ<t!#QL~!#QL1!#}q%bO!0<M$!s5,p+05P!#QV~!#QV~!#QV~!#QV&z!#QVV8@!zmL!#9y$S=d!#QS-!$E^$[f!$&g$!#8s3dS=e!#Bo&!x9,!xE~!xEAO4!$=Y1!$=_,!$,C%g03S;S=f!$=a%T!$=abO!s1,P!$=a/Q!$>/5!$-V,!$=aI=gQ9MO2S=h!#np%hQ<!00S$!$/g-=fQ=gQ9OO2S=!4+Y%=i!sO>PO2S=!0`2%=jQ7s!sO;QO2S=!1lq$Q=k!sx>RO2S=l!sO&l!#Xe$!sO8SO2S=!1d;$Q=m!sO>TO2S=!1eG$Q=n!sO>WO2S=!1ba$Q=o!#7G$!sO8hO2S=p!sO&p!|%%2!$?I1!s$%S=qeQ=qeg03TES=rQ=g!$?J%7vQ1CO2S=sQ3h!$^_%9MQ<[O4S=tQ2rQ!s@0O!s@&u!s@4PQ7sO4S=v!s@4Q!sZ&w!s@4RQ<fO4S=x!s@4S!s@&y!s@4T!s@&z!s@4WQ<pO4S={!s@4hQ8@O4S=|Q2uQ=sO1S=}!zg5S=~O2S>0eQ>0Q1NQ4BeQ4BeS>1g03UTS>2!|r&U!|rcP!s1,QQ!|r/R!}@6!|r&R!|r/S>!|uAQ=}O2S>4eQ>4Q<:g03VcS>5!$N?%T!u>&V!u>cQ!s1,R!u>0S!ud6!u>&S!u>16!u>@S>7Q3hg03X1S>8Q2QQ9dQ2iO4S>9O4S>:Q1VQ!uN-!sU$Q!sP&c!sP&;O4S><!sP?!%lD$9Q1KQ8^O1S>=O3S>>Q2WO4S>?O4S>@!sfD1j!%m+$>A!s^&BO4S>C!$=:$>DO2S>E!$<y$!}{%8\O2S>F!#lp$!wD$!$oZ$kO2S>G!$=@5!+wA%S>HO1S>I!sm&3rQ>!,>D$>J!#>>q!$=@$!$<r$S>K!#WM+^!$=@4`!sL&L!$<H1>M!$=C+[!$=C&>N!sb&!s>+!$=C7]!$=C8>O!#?t[!$<a,!$j:F!#r\&!$xr,!#?[I>P!tr&=8!uL'lf1!$u<%!#?\5>Q!$=C/6O3S>!#>r$!#Di~!#Di$>IQ!yQt>KQ>MQ>NQ!ws_!$<1I!$}r%!%J3'>S!wkKT!wk'BQ1WQ;h!}3&U!wg7V!$;c/!wg$!vq%!#D3~!#D3'!$J8'lQ;JQ>7!${~$>X!${~0>X!#3J-YO2eg03Y=S>Z!sY$dO2eQ2Qp-0Q82!#4j%>9O3S>[g03ZHS>\!#56-7|!sJ0]O4Q!so%>]O2!&3[,101eQ>:eQ<:Q><Q>E!#5:+!&+#$!3G&$!tt'!s8%!tv+!z=~!z=$Q4vQ!0nw%!#ZY$MO2S>^!vy$!|j~!|j~!|j-Q!#U}b!|:ES>_Q!#UK$!{~1S>`!vs-I!#UD~!#UD1!{s6XO2S>a!y}0Q>a!y{,O2e!zz&9c!{k7;O3S>bQ!{f;!sE$c!{f,c!{f6<!{f%@Q>D!{f$!ts,!#B8$9O2S>d!{k+,1SQ>=!tm+S>e!sY&29!s>$S>fQ1HQ2Qg03[RS>g!th+1PQ>dO1S>h!$m~$2WO3S>i!|X~!|X'1!$R~p=<O7S>j!zJ+!%$S]!0w^0!w2%kO3S>l!#8c'm!$1`I!si%!wI%n!0w82!#^aD>oQ1!$TL%Q=AO2S>p!xz/f1!tl&qO2S>r!x{%f1!xy/!|s1s!%6r'26O2S>!1'P$!#\>~!#\>%:Q>fQ>iQ!%,QB!vt@>kQ4uQ>n!$L`&!vZ:Q>f!%,,&S>ug03\RS>v!}B,dQ20!#@5~!#@5`!#E&+>m!#?`Jw!#DM+>r!#?U6xQ!#D-~!#D-~!#D-~!#D-7!}q%>lQ7{O3S>y!}i1!wWJz!#D9/1lQ>qQ1pO!1%u4!wg'{Q!#D-~!#D--Q7qg03]gS>|!%|{&!'2}%!0~6'!#N;%}!&Vt+>|Q3rQ1Wg03^A!s]+!sU'8bQ!'2~j8cQ4u!'2vE>}!~A'O4S>~Q1!'2?&>d!'28-1lQ>dQ::O2S?0O2O2S?!&eO$f1g03^cS?2!s^-3Q1<f1O2S?3O2S?4Q1[Q?3Q?0O2S?!'m>%!s<+!t%%!$gw$O2S?6Q:CQ?4Q?5!sJ4!%2W,pO1S?7O2S?8O2Q:EQ?4O1!%3,@?3Q?3!%2w%!tg%9Q?0Q?8!%@n9l!%@nEl!sS&!&0o41l!':]%?:!&0r3?;Q>dQ>d!s]&>dO2S?<Q::Q?7Q:OOBO<O6f0O4S?=Q?6!#Vs5!'lP$2S?>O1S??!#:g%3rQ?!+\_$?@!#Vswa!{8%?AQ=]!#Vi2c!$m'6?B!#Vf+^!#Vf&?!157$X!s>,!#Vf7`!#Vf8?D!w'&!|-3!%RkE!#@YU>lQ4uQ!%RMI;`Q4rQ>y!$Ji+?E!#B#`g!tLT=:!tL-F!$+]H!{Y'!#AH$lf0!#AE$?G!$bW$[f1Q1lQ?G!}]-!3%{$Wf1!%bp+;e!sA%I!#7?3_f0!~t&C!1$T$fAO3S?J!#4$$!s+$!#7P}i2j3Hx!#5=$j!}A&!'?z%O8!#qo2!#T_%!uv%K!#Tr-!#D;,Q1VQ!#J$&Q!#I{0?KO1g03_JS?LQ2hQ>=!sr$O1S?M!#J5%!#Lg%!#LD/>>O4!#Lo4?O3S?N!#Lo;!sE$O!#Lo'?O!#Lo5@!#Lo$C!#|v%!u]+8ZO2Q>GO2S?P!s<'!%TN$S?Q!uP88ZO1S?R!#LM,?S!#LM~!#LM^!#L-p=FO3S?T!#K{&?UQ>S!#K;E?VQ1CQ!#K031jO2S?WO2S?XQ>U!#Jy1?YQ!#Jl~!#Jl2?QQ?S!#?Q`=FQ4uQ:x!#?QB?Q!#Jl'?ZQ!#Jg,!%NT$!#Jg~!#Jgi?U!#F6I?[!#Jg+?X!#E~5?\!#Jg~!#Jg~!#Jg~!#Jg>?T!#Jg$?]!#JgV?^!#Jg2?W!#Jg??_!#Jg~!#Jg0!#HE-8Z!#HE18Z!#HE%`!#<K$a!#HE%Q!#H@'8Z!#FM%b!#H6&`O2S?c!#H6%b!#Gj+8Z!#=W,dQ:CQ?bQ?c!sJ3!#G~$e!#G~%b!#G~H?9Q?`Q?e!#Gs_?;!uw$Z!#G?%8ZO2S?f!#G?7gQ?dQ??Q!#Fhs?AQ?BQ?CQ!#E?~!#E?5?T!#CqS?]!#Cq,!$LR+!#C|\!#:9$i!#C|0i!yK-jQ!#Cd6Q!#CP~!#CP-!s+$!#CIJ!uC%kO2Q>Y!{r&!#@g8?kO1Q!#C4$5;!%UC%S?l!#C4>A!#C46BO3S?m!#C4;!sE$n!#C4+n!#C45Ce!$8h,g03_jS?o!su/!$2=$!sx$O2S?pQ>9Q2rQ?pQ>;!s/'?!s/'BQ2uQ?pO1S?q!$'O&S?rO4S?seQ?sg03a9S?tp,2fxQ1rg03bKS?uQ1s!s%~!s%z9hO1S?vO1S?wO1S?x!%C'>!s$yS?yQ2rQ2QQ2i!s/4WQ2uQ2Q!$<:&S?zQ2rQ1?Q<TO1Q3pQ<TQ9UO2S?{!s?6XO2S?|!s?6!%jo&!sA6iO2S?}Q2u!s?'O1S?~!xw+@0Q<VQ=~Q?!yu$WQ!$37[R!s1,!sb'!$37$T!$3]5!$37%T!$37/@!&[a4@2Q90!$38$Q!0?A&5UQ2Ng03ceS@3Q9\Q8mO1S@!%R5$TQ96!#_m%!s4%\Q2k!s4+<M!sK-vO1S@5!s7-wO1S@6!s7-|O1S@7!s7-}O1S@8!s7-~O1S@9!s7'N!t5'!s/49_!s/'U!sd,9:!tu,6Q9;!s40<!s40=!s40>!uG,O!s=-@!s=,Q!s/'P!sF-C!sk0D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40LO!xZ$!zA$3!s$ES@:!sEA;Q2rg03e4S@<g03f@S@=!&|Q'g03gLS@>Q9iQ<PO2!%XC$@<Q!sJ%29Q20Q9U!%XC$@<!z=%?O3S@@Q?!$@u&!$AZ'!$AI'!$A8'!$A#'!$@n'!$@]'!$@L'!$@;'=|Q!$@D11t!%Y3%<Z!}G$@A!to%!sJ0!#g>%!sB8u!s=9v!s=9w!s=9|!s=9}!s=9~!s=820!s=88d!s=897!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=%!$HT6!s$QS@B!s;5Q2rQ>8Q9d!s/'c!s/&>>!s/'AQ2uQ>8!#3m$S@C!s,%DQ!#Al'>8O2S@EQ!$Ck$!sk%9dO!~j%EO1S@FO3S@GQ@C!s[&!s%%<TQ1CO2S@H!'Ut$@IQ<TO2S@JQ3hQ!s4$!s/$HQ7vQ3h!sV%!#4A$O4Q20O4S@KQ9i!vS%!s\BXQ!0hU$wO4S@L!'2p+!saFNQ2<!t?&Q9X!sYK6!sY+!#5m&J!va'M!wB$9S@NQ<8Q4;Q3fg03hZS@OQ3n!%r~$2S@P!t$$!s9+Q!sU$O4S@QO2Q1HQ@Pg03iiS@RQ1rQ?uQ?yQ2WQ?zQ@0g03k0S@SQ2L!#?w%!#oS$@2O2Q?rO5Q!%t7&8Q@QO3dQ4mg03lBS@TQ16f0O1Q16f1O1Q1!%kt$6f2O1f1f0!%wQ'83f3f2O2!s/%1O2O3S@!$5O%!sI,!%M>$!s/$0O2!sc&6f3O1f!2E$,S@VQ@U!sB&4O1!t$$!sB&g03l`!+-8%3f0n20!#IX&12!s-%0i2k2b!#L0$ki2l2b!&bE$l!s+$^S@WQ!uM4@VpB112k!s+$!2Mu$^S@Xf0Q1<Q2MQ1PQ2LO1S@Y!#S?%2L!w=%!uM$!sK%!uO$Q1<Q@YO2O3dO4i2m1HpB212mS@Zf4f3!u/&L!'N6+1Vg03mDS@[!$Pk%X!$PkbS!s1,TQ!#DZ-U!sL/!$Q-'d!sA+!#DZ+\!~x4!$Pk/@]g03nOS@^Q@NO1S@_!xw%VQ!5J}&Q!5Jx$3oYS@`g040gQ<Vg0425O2S@aQ@_O2O!5Ij%@b!%r_%1I!y6%S@c!%xT%!+av5!vO$43>S@d!#Nt%VQ@]Q@NO4!'Qn4!+gw%5!+gw10!%so%@]g044HS@e!u>&fO2O1g045PS@gQ@]!sb$g046]S@h!sJ&iO!/F\$!'MG&!yl$2!'sV-1VQ!x<+Y!x<cT!s1,U!x<0V!xb6!x<&V!x<1j!x<BkQ!x/0!wV+!wM+[!wM8Q!wH+WQ@k!wH:!0>#%5W!wH:kQ!w;%Q@gQ@k!ss&!w%9!'WRI[!t@&Y!'WR$@l!'WR,8n!'Tt%S@mO!'oS4!1;v$S@!%q-$!'RGP[!'Tz'!01t%!%ji$S@!'TzDY!#E}$pO!'T}DXO!'T}=Y!sJ0!vY%!#eQ&!u\1!},$q!u\[jQ@!'T},!tD&W!t<$!'o+D]!~@%rO!'o/K!|_1[!|_cV!s1,W!|_0X!sL/U!|_0X!|_1s!|_Bt!|_=!uo3!|V0YQ@t!|V/!zz-!|?+t!|?/t!s\&!|?3!vP0\!vPcW!s1,X!vP0Y!vv6!y+,!vP/u!vPBvQ@_f1!vP5!yM+^!yM%w!v\>ZQ@v!#449!+p/%5!+p/$S@x!~r-!vv&v!vv/v!sv&!vv1!#4/I_!t;&]!t;&yQ!#3s0!#3eW_!#3e'!02L%5]!#3e$z!#3eC]!#3e${!#3eE\!#3e>]!sJ0!}h'S@|!#3h+!#3ZW_!#3Z%z!#3Z+!t9&[!#3Z,S@}!#3]>a!y6%~!y61SA!#3`;SA1f0!|3,^!|3cY!s1,Z!|30[!sL/X!|30[O!$xMJQ@_f3!|,51If6!uo$A2Q!ur3!|&0]!u]&_!u]cZ!s1,[!u]0\!v'6!u]&\!~j0A!u`ASA4!#5Y/y!}a+4!}a&A4!}a-A4!uU%!}a3!vG57!vG%5!yG&b!s5%6!vS>^!vS&`!vSc[!s1,\!vS0]!vy6!{i,!vS/7!vSB8!#5P9!+t@%5!+t@$SA9!vm+5!vm'8!vm/8!sS%!vm0!#5NIc!t9&a!t9&:!#5Nfc!#5N'!%T[&aO!x#$;!#5NCaO1O1SA<!#5NE`!#5N>a!sJ0!#5N'A=!#5Na!uQ$jQA;!#5N+!t9&_!#5N-A>!#5N>e!{,%?!#5N2@!#5N<Af0!|&39!sl%B!s{&d!#IfAa!|#&c!|#c^!s1,_!|#0`!sL/]!|#0`!|#1C!|#BD!|#/A:!{e+8!{e'D!{e/D!uU%!{e1!uq/b!uq&d!uqc_!s1,`!uq0a!v?6!y5,!uq/E!uqBF!~r:!+v<%5!+v<$SAG!v3+9!v3'F!v3/!zl$b!v3/!~pJ!25v%5!25v$SAH!~pg!24t'5!07u%5!24t$A!/gsC!sO$1SAJ!~pF!24w>5e!sJ0!~p,K!~pb!24o%A!/gn+!t9'cO2SAL!~s-M!~s?!24u5SAN!~p=Of0!{H,d!{H&f!{Hca!s1,b!{H0c!sL/`!{H0c!#AHM!~5-H!{$+!&QR&!u:%g!u:cb!s1,c!u:0d!u`6!u:&d!}\1P!}\BQ!|y/Q!xb$!|y1!|d3!+x5%5!+x5$SAR!us+=Q1P!#}G$ASg047fSATQAT!sS%>hg048nSAU!'t;+!+wk$3Q?RQ!s=%!yz$!tI'SAV!$8I'!w/&!t:2!w/+h!w/cc!s1,d!w/0e!wU6!|&,!w//W!w/BXQ@4!w/+X!v3%@@!w/>!0Ej%5!0Ej1>QASQ!vw+gQ>hQ!vr/f!vr3!~&+f!#3=+!w',!}[%ef0O1QAVQ@WQ!#hE&8nQAS!$<V&m!#h=18n!#h='AS!#h=%!#h8%AY!#=o&J!sP$m!6M?&<!sm$dO3QASO3SAZQ8tQ1=QASQ1=!uu5!2;L%5!2;L$SA[!ux+@f0!uw,i!uw3h!uw<!-`j$5!-`j$3SA!-xp$O3i2n1!%]U$n!#`3%O6!t^5!-f:%5!-f:1?!vG$!t\'h!t\3g!t\<!0FO$5e!wU0g049kSA]!#:}F!0Bd%5!0Bd$SA^!#:}f!0Ab'5!0Ab%5!0Ab$A!,z9C5!0AbI5!0Ab>5k!sJ0!#9&+!#:w_!0AW%A!,z-+!t6'iO2SA`!#apG!0AZKf@QA]!w~>l!w~&j!w~&a!yb+A!#gH,Ab!vg&!6Cv9AO5SAc!xV\l!xV+!-fy%5j!xV%!3Ld%!#Hj'BQ2ZO2SAeQ2^O3SAf!sD3`O2SAg!xx0j!xx5!sR%cO2SAh!y&6i!y&0!sS%fO2SAi!y40j!sT0!#A-&j!y7dl!y7&!3M:+!t9'hO2SAk!+P%$!uB'AeQ!6@Q,AgQ!6@>%Al!yX81If!3,w$Am!ya&n!yaCQA\Q<:!#;<&!#5P,Q8nQ!#4f'!y5?@O5SAn!y5\k!#5%+j!#5%2i!#5%$SAo!#5+5!2G@$5gO2SAp!sM%q!z#&i!sf/SAr!z#2A!z#&s!z#&t!sD3!z#$u!z#0i!#Gx$vO1SAw!z,2A!z,&x!z,6hO2O1SAy!z0/A!z0&z!z00i!sW0{!#4A2SA|!z3\kQAq!z4$rQApO2SA}O<SA~!y~-s!y~$SB!+^M&Au!&u#$B1O2SB!tS,B3!z/3B!z/$B4!z/&m!s5%5!#Hc1B6O2SB7O2SB8O2f0Q<:QAnQB8g04:ESB9!yr8!u2$f@Q!6HBG!6GP'SB:p+05_f8Q4mO:!t9$|QB7Q@nQ6t!#rx&Q!$MJ$f0Q44Q4Bn0112n!+L1&i2o1e!|/$oQ1NQ2Wf0O6SB;Q44g04;ZSB<!~ZW!{Q,k!{Q3!0Vz$3SB=!#Ez,k!s9%>QAdO<QAjO2f0O!%;M$mi2p3Hc'!ts$pQ<:QB3QB6Q@q!uf$~QB2g04<9SB!+YtS!2|t&5kQAo!yJ%Q8Zg04=RSB@!stS!uu&,2HH!sz$!uc$!}[2Q>!#UL$Q?<OCQ?fOA!uG$0QB1g04>lSBA!zd&!#HY-l!#HYbg!s1,h!#HY/i!sL/f!#HY/i!#HY/BB!#HY@BCg04?JSBDQ@;!#3|$BEO2O1!~X$kO1SBFf=Q2ZO1SBGQ4;Q1=QBFO2SBH!+Ld%!um$BFO3SBI!#FE%BF!}2$HQ1=f0!}o$!#E%$!#Gz-BFQ2l!$19&k!#Gz1BF!#Gz'2l!#Gz/QAe!{Q%Ji2q1!'hG$qQ!wE&u!wE&BCQ!uG&`O2SBK!uG$2nf=Q2`O1SBL!u?&2nO2SBMO6QB1!u1&2n!u10n!u1+BMQAg!tI%!$ZG$qO4O4i2r2_H!sI$!~F%xf:f1g04@TSBOf1QB:Q2wQ4mf0O5O2i2s2Hr!sU$!'eE$0SBP!%iM-i2t3Hms!t/$t!|V'u4__rc!s4$u!s\$ti2v4Hinv!s4$v!%%s$n211100001012!s/$0!#PA$mi2w3Hf!tE%w!sSEx2H!6Sz$x!sRC!#Ck%!sL&0!sL-12H!sL$212oi2y4Hsok!s4$yi2z3Hfb!s3$zi2{3Hv!s3%{i2|5Hpin!ut%|i2}4Hsc!'<z$}i2~4Hsc!sy%~i303Ch!v1$30i312E!s?$31!#^M>!+^&:Q2WO1Q8iO2SBQQ8lQ!+[vKB!-}}%!+Y]4B!-{g%!+X\'!+X3<ei322H!vp$32f0O1Q3mQ8sO!zP%CQ!+Ws$3mQ8vO!$;E$K!|:'u!'v?$BR!z1$AeSB!&'/&F!%+>%!'Zz+1z!sS&TO1SB!$=%$!+YO&GO1Q1lQ5@Q1zg04BFSBV!sA/!36r0!s:-!#<3&Q!39|&!sB+Q4!'30$!%,}0!6,J&SB!5R8$QBW!%-5/g04BcSBX!sU2Q1[!u6&2SB!4Dz$!s7%!s~'!6$&&SBZO2Q1WQBZ!sT$!s~-CJSB[!sU2QBT!u~&!uf+J!tA+X!uS'g04D0SB\!sH3!sc+!tU+!3[p&!s5,!v?+!t/+!sJ+!s_/L!s;-B!1Tr+!$q+$!x1,p!x1&]O1SB^!x1'!sS+!x0%p!t:$!sh/SB_O2Q8B!wv2!t30!'RL%!sT$`Q1VQ9zQ1[Q8B!%3p/QBX!s^6p!w`&a!w`'p!t;$Q1W!sf$!wN-QB[!sf2B]!wH'_!w9-QB\!sN;8!-Wr+!sT,_!s@&!v]$p,!+R,%Q!vB'!s8%!v=,!sH+SBbO2Q8A!v80!sf-!v$%}!v$$A!v$3!sN-!up/A!up&A!up3!sV-!uk+b!uk1!sI68Ap,1S!sJ,b!s;%!ua&!&6F$!ub0!%hX$!uc-!%hi'O2Q>L!ua1!sB+!ub&!%9[-!%9w%BcO2SBd!}d$c!uz4!sN+!u{0!sg%b!sg&e!}J&e!v04!sK+!v1-!u#$!t7%!v;2!s>,!sT+!t7%!%@a$SBf!s3$!}&-!sC,!sS,e!s6'f5Q4;g04DVSBgg04E<SBh!{l'!v0$eSBiO1Q!%R%$!&TB$!sA$f=Q!s?'=_Q1[f8!s?'E!s?+!6|p'!s?%MQ4;QBgQ!t0&!#6P$4?eSBj!sV%!6K0'!sA%!%?m4!2iX$2SBkO!'+`%Q3rQB!4cE$!$w}$!$wq^1!$y~3!+Fi%4E]SBl!+FN$g04FISBm!s1%G2!s-&S!'hx&Bn!+F]%20O2SBoO3SBp!+G1%!s\$Q!sH+1~O2SBqO3SBrQ:ZO3O3Q!t5'!sI&8dO2SBs!sf'o!sM':WQ:\Q:]O2SBtO2O2SBu!t|%Q!s/5:W!+HY0|O2SBv!s:1wO2SBw!s4'vO2SBx!t8%!t2$y!t'<!sA6!u9'!un,rQ:[!uU1!uJ/!t8&!u?'z!sn'!s/\!$|o$!#Im2!s$3!$}7'!+I>-!+IJ8!s<&b!+I+0!s4/f6Q:d!+J4=:eO4!+J#':a!+Iu2!%f'C!&HJ9!'wkU54!'h5/O6SB{!&6@Lj!%0-$g04H1SB|!sw'!'qe$mO2SB}O3Q:g!%v%/!t''!%%49!&MEC;X!sjD!&MgD!&L{f!%'-Tg04HT!xb$~!'+#2!&e1/;W!&X4lQ!#4w4BT!'|]'SB~!#90$f!#Fp+f6O2f3!#;^,;!,WD%f!6Qj%!sc'!+>#-6zO2f7O!'s?&7!+?M$!%t8$!sM%;=f8!sF+8!+?m,!sF'@!sF06zO2SC0!si&!#<y%{!+@X$[f6!&g4'!tg$7!#D7$C!,ld+!s+G!%,Z'!s+$!&O,5f0f!1do-1SfVp+067!#E|$63O1f\f]f^fbp!-WT&Pp+04_O!3^1$!%-Rd!%Jd&332H1pB2133i342H6!s2$4i353H!+=_$35i363H1!s@%6i372r2!s2$7i382q!s2%8i393H19!s3$9i3:3H1!yc$3:i3;3H1!yv$3;!sk'<3H15!s3$<i3=2r!t9%=i3>2q!s2%>i3?3H14!s3$?i3@3H13!s3$@i3A3H!+?;$3A!tr'B3H!+h7$3Bi3C2!+h4$3Ci3D2q!s2%Di3E2H!tq%Ei3F2H!tp%Fi3G2H!to%G!s+$4i3H2H!tn%!$bl$0i3I1q!s7$Ii3J2H!tf%Ji3K2H!te%Ki3L2H!td%!wa$3!&BX$m!#P\%pQ3mQBRO1e!,$_/3mQ8xO1QBSQ2hQ1o!%zU$3i!&a,%zO2!s0&k!#Ki/k!zX&2O!,'B'!sd-j!sd2SC3!}='kQBVQC3!%O['o!s3,!#K|-!s;&Q4L!#Pm0!t3-k!t344!%~M$C5!|[$QC5!%m~/QBXQ!sI&Q1[!u9&2!#FK&k!t,3l!t,46!t,&!~m&C7!#Lb3!sI&QC!#]}&BV!sz0m!sz48!t^&!#M%/!s<'!sm+!ti2n!sm4!+JD$QC9!#Q?-!s<'!sg5o!xL8!#QK$!sH$40!sH-!#VD'!sA%!4?t$SC:!#6X'!t;$:!#FQ&1o!s3,!xA0!s;%!#V02!s{%!u?';!sJ$SC<O!x1%<!so&!x1-!sI%Q!#Uw1!sm%3!sm&=!sm&>!wq&>!wq5!sI%!#Uq/!sj%4!sj&?!v>&!wa1?!s]2!tI+5!s]&@!sG%C@!wQ0!s<&!sW/6!wK/Cf5Q!#JA&!#KK'!u9$AO2SCBf=!#Jw0!|L%4Le!#Ke1!s>&!#J3-!%bP-!#J?,1!#I|5!#F9,!#I<&BvO3!s:4w!s:+:Z!#Ig,[!#EL'!#IX11}!+jH'!#Hb'Bw!#I^%!#G<'!#FR+!#F48ef2!#Eb,!sC+cf3!#E>-!#E<Y!#DNK!+4J'~O3!#DY'Q!#DT24O2O3Q:w!#DQM!#F}m4|!#F}1!uRI!'GW$:w!uR84|Q;1O3Q4!#FuN!u3W;`!u3<!%J8l!%\|$!%J8'SCC!%J;F!3ud'!#FS-X!#FM`Q!#FD2~!#6l'f!#7D&!#F@&5!#F@1C2!#F3+!#<t&f4!s[0k!s[$2!#Fu0!#GM'CD!#72'f4O2SCEQ1[f4!#7q'HQ1Cf4!#GE0SC!+\x>!#ES=f0f:fAf9p+04@f@f?fFfGp+04AO!,';$;i3!,,a%!#@J$3Mi3!,,a%3!#A#$Ni3O!s7&!#AU$Oi3P!s7&!#DP$Pi3Q!s7&!#B1$Qi3R!s7&!#BN$R!s+$!#A_$H!s+$C!s+$D!s+$F!s+$!#Bf%!sJ-!%NL$!#CP$I!s+$K!s+$!#BI,!sz%2m!#A],og04I7SCGQ1yp+03i!#<Z'XO3O1SCHeQCHg04JEp!,MZ2g04JgSCI!'76%!sB0!wy$!s5'!sD$O2Q8iO3!,NK%!-v8%!,J|$Q2QQ!sm+!,K>&P!sm1!0O]$5O!$\&KW!%Dl,O5SCJ!#q'2f3!#prNf!2FuZ5W!$7='!28L%5UO1O2SC!10cC!sO$1SCL!$<pET!$<p>U!sJ0O!#r_%SC!$OY&!u[/i!u[]jQC!10h+!tC'S!t;$!$Ps%CN!t@&!$<}7Y!$Ps5COO!#t^9f1!'o<'!u\%!2F^$!+7t$!+%U'S!&[/~!&[/;!#G'$!sq&e!sq/!xK,R!xK%P!$QT<O!$%]3CQO3SCRQ!,G]+!+'A'!+'S'!+'e'aQ!,E}'1eQ1jO3SCSO2SCTQ!,E}5iO4SCUQ!,Ex+iQ9[Q9^Q1jg04KKQ1y!+-n$2SCV!,F0,CW!sZ/g04LYSCXQ<QQ9UO4SCY!t;-!tW$!,FO$?vO1SCZO4SC[!sg2MKQ@>Q<QQCZO2SC\Q!sM%]!tj2g04N=g04OKSC^!,Gq'CZO2QC^QC\!s9$!,aS%!|~$_O2SC`!u1/a!vI-bQ<NQ8_!%Hw%!3p[$SCbO3SCcQ!vV%d!uA,!sR%!uA&wO1SCeO4SCfQ!,Hb+CgO3SChO3SCiO3SC!wF$kO3SClO3SCmO3SCnO3SCoO3SCpO3SCqO3SCr!+?c+S!,Hv/RO1!s0,f=!,Hv/!sB$!,Hv0S!+?c-SCs!#l95!0UX%SCtO1SC!,Ht,C!,2D$Cv!&,$w]!#p5$C!,Io%!s9$!&\u4_!#rB/!#=q&xQ4UQ!#:M&4=O2SC!5/q$SCz!se&CyO2Q4O!#O$+!sU+?O2SC{!#S{/!s~'|!%yp%!+A{'!vb$dO!+A{~!+A{$!+9a$!#\_%SC}Q!,C0'R!+AG&C~Q!,Bh'RO!,Bh9!/%N$D!&zg$!sf1D!s@$2Q1VQ!sF4AO2SD3O2SD4Q:CQD0QD1!s+$3Q:D!s/$0!+B5%D!%AV$!+B5@!zh5!+B5&!ts,!+B5/SD5QCuQ!z%tCwQCxQCzQC|!+B>/!&3a'!&bq&SD!,Lw0!60\$!&3a4_O!&3a7D7!'?\'p!'5071!#Qu,!#rc19:O2Q:\!#r?&D8!sM&!s/~!s/~!s/~!#sSI!s$C!#ssK8!+ds/8O2f8!#Tq-SD9!#U&-!sU+!se,!s_%7O2O4SD:!#tA3:ef8Q:bO4SD;!#t?+c!t41O4SD<!#V+C!#O{?1Q!4PZ/D=!#RnvB}!#tz2D>!t6w!#W`$59O2SD?!tA4@!tAZ:hO6SDA!#u2e!'Ml9rQ=[O7SDB!sg[!,>`;;O6SDCO7SDD!#vw~!#vw]!#Wm%D?!#vm&!u@:<O6SDEO7SDF!tTD!'FJD!,;rZ;2!tn;=O6SDGO7SDH!#YN+6!#x{0!#y/ji3S4__x7pB013Si3T4__x8!s4$T!sH$!'Gq&B012ii3U4__p4!sF$U!#:%G1[!%X:$SDI!#Y7%8!#Y71DJ!s?&5!s?3KQC1!s5-L!#y:&Af:!#T\%lf:!#yZ$9O2O2SDM!#Z_+;O2SDNf=O2SDOQ1VQDNf?O2SDP!#zp+8!&?5$DQf=!sw+=!'j1$DR!,9<$SDS!sV,9!+pD$!sz$T!sV+6zO2SDU!tR'!%~e+f<O2SDWfCO2SDXQ1[!tf+YQ1[f;!#]1%VQ1c!7`B$VQ1!s@$=!#Dd5!s+h!#{SCpB113S!s+$T!s8$!'V1/!s>$U!'av'!%$O&f!#Y4$[p!/na$!v,$Z!'L>%!#G8-BO2SD!6a0$SD!2Rw-1S!#A,+p!/^?%5ep!$:Y$!t1'fDfHfIfJfNp!43]%28p!'L_%!01t$!#Rs$p+05Vp+05WOI!{o$!#Gt~B212gi3!,e&&!#{[%!sV%!&n8'!+ZiDT!#Y[%!$XT'!'01~!'014!#u\$!#V@@SO1O1SD]!#V@ND^!&yf$D_!,;o/!+]87D^!,;`'pB!+]83SQCQ!,;Z/CRQ9YQCq!#Qv/!,;Z&!xr$Of?!,;Z+O!uB$H!um'!+jG,!#J,~Q!#OP2p!%;'%B!#OK~!#OK0!#R?%O!,;f-O!#O;+!+N`,!#N|$`!#47$!s>/AO2SDa!+j$$<eQD`!s+$aQ:DQ<eQ<e!#Nq%<eO!,;YF!wc%!,;Y+O!+iq2!#N_~!#N_2D6QD7Q;RQ!,9J&cp!'Y5&OO!'H;~B!+fv0!#398SDb!#3<FD_!,9SDD^!&1Y$Dc!|p@Y!|p1]QCp!|0~!|0/;YQ;ZQ!'&?~!s+$!#XO0Dd!,7-/CQ!vC&e!s4'!,7-'Df!,7-1!vN%]!vN1`QC!||$3!sz1_O2QDf!+xa/!se%`!se0CTQCn!w5~!w5/!#V#%!&DgS!,4~v1eO2SDgO3SDhO!&E3F!sf+=FO3SDiQ!,5+V!uy&!,4T'!,4J&!t\%j!#D?'2!&C-$Dk!,4P;!,4M+ap+04:O3SDl!t?$!#82~!#82-!,4V'De!,4V-CQ!#<n%m!uL&n!uL'QDm!uM&o!s]&!,4\5!zb$CT!zb1UQCm!#<c-!'6W$O!-;j&p+03n!s''40!#<p'3n!#<p-3o!#<p~!#<pA4@!#<p~!#<p:3nQ!,5k%!s3'!,QX13nO2SDp!#<e$!sT&SDq!#<}$!s>/pO2SDr!#<}$DpQDq!s+$rQ:D!s/$p!#dp&p!#<}F!ws&!#<}'3nO2!,5k%!,3:%!weS;sQ;tQ;uQ;v!#kmM!$_w%!v''5_!#kj$Bd!#L0-Q4UQ!#jq%!#d_%C{!#kE:AO!,PP6!#>/%1!'3Xp!$RbC!$/S,SDsO7SD!'wS+Dt!#4^BQ1CQCBQ1VQ!,$J'z!#482!{@%Bp+04CO!,$?~!,$?1!#@G:u!#@GGc!,6RDD^!,$H>!#4Q$U!#4Q0WQClf4!#=p2CV!#<t%!#=]4CW!sg1YQCk!'k'$!sa%<QO2!#6N&U!#5{7!#An0C[QCj!#K`/!-_^/!s/+f<!#vV%!s@+!#5z&!sI,!#5~~!#5~=!-a[+!#6&~!#6&6!v',!,7C&!s7-!#62%71Q1[!sO1SDv!#6%$!sB3AO2SDw!#6,$71QDv!s+$wQ:DQ71Q71!#6,%71!#swD!x/4!%&i&!vJ'!#L8~!#L8F!#r|V!$Dr&g04PY!s-%QBQ!,Dm%QBxO3Q:[O3SDx!#sA'!$f?&!s/9!#pM0!#om=D9f8!$cm$8!$cm+!#ni$!$dF;8Q:cO4f2QD:!#ns$z!#7]B!#m6~1LO2SD{!#m63|!tA}24O2!t>4}!#jm|!u_&_O2SD!+=M&!#m{$E!#iq[4!#IUF4g!$GR%:jQ4~!ya$!+Q|-SE1!'wn-!#p5RDCO7SE2!vVw!':8$!-0D+E3QDE!tz\!#oXF!';K&SE4QDG!t9F}!#mo?!#mg^pB013Sp!#mW9p!#mOLDLQCDQDKQ1VQ;Ef;!#8'$C!5C=%f4Q5@f8!,RA$!1T@&!sQ$Df>O2SE5!#H%&!$6S$f:O2f@!sI&E!8^y%!,~Z%Q!,~K~!#joIDZQ58!#jQ%!#j92!5>'+!#jC4c!#>g+HfI!+7w$dp!4qV%!#j>$@!#j9+OE!x7$!#DG~!#DGA!#]eI1e!#]eDCZ!#DDA[!#Br0]QCi!#Az~!#Az+!{=,!&w?kCC!#x|:4O6!+-NN!#Ys-gO3SE6!#9=&!~UMd!}n-VQ;~!';g$Wf1Q1l!&KI$!#Xt6!{d%!#sC'c!$:T,2SE7!{41p+05U!%EU%!#EQ~!#EQ/W!#JH&Z!#Ie'C\!#Ie7!#a,0CaQChQ8t!&pT&Q!#KA'g04QkSE8Q2QQ1Cf0!'MN+X!$O00SE9!sJ%Q2U!#YI%R!#E,,SE:!-~z,E;!sn<O!$Rk&!wo$n!tc'i!tc/QE8!sf+E9!sX3!'6$B!#@HV8c!$\s3!'6A9!$DB%!uT+!#~N,!'6Z&!u>8!$n;$!u>$e!va,Q!va0<!va/=g04RISE>Q!%Dj$E!32J&!'R:+E:!$iY'!s</<O2!sZ'!3<{$!sJ%g04RdQ!t3/!#3s~!#3s/!#IiTo!$=_,E?!sE&!s/~!s/~!s/~!$=_~!$=_$D9f3!#L?';!#Lc,!#L]+!#LV$!#LSd!#KZD!#JdE!,|Z[:m!,9}$E@Q4uQ!#Jg+!saFD~!+tt$EAQ!-OD-O7SE!$:DC!#GcCr!'4>-!srA!#L]D!#JmE!v_\;1!-$;$EC!v_N!vQ%!+cp'!#J7E!tnV!t`%!-YYI!xn%!t`O!#AF8E4!#MjG!xnG1!xnJ!#R'<!#N10!#P%D!#R>';`O3SED!#B`'!s$9!#NM~!#NMOF!#<f$f6!$<W1EE!#t/%C0!-NB&;>!$;E%EF!#N#%5O2QDOQ!$<,$!$;D$DR!$;:$!$;g+:!$;g'!sF$U!+iV%!$;C'<O2SEGQ!$<|$F!#lt%!#>A&lf<f=!$;=q!#OFjE7!$:~%!%$I%!$:{4@O2SE!8oZ$!$:x6!&U%$4@p!&6-$!#GM,cfFfGfHfLfap!5Ps%26p!1D&&!14b'5!$mw$O!%4q$!#Gz~!#Gz,O4!%5'$!#C63!#Fj$E=!#G7=I!#CX1!/n'/EJQ!#CA+!2y9$SEKQ8!,,R%Q8CQEK!#Bw'SD!se1!$&B~!$&B0!#slT!+b<,4s!#rxF4wQ;S!zo/!#l',fa!#rj~!#rj,!x^;!xV&J!xV<Q!xV0!#qi2`!#qi<a!#NA0dQCg!$/a~!$/ae!#<K9;a!#9&@!,6|$!#@5'!#9a,!-@I_!$0I$CbO2O3SELQ4uQ!$0LI!$0>%!so18_!so%M!tu+!$0TO3{Q;fQ1WQ=!/EC$!#8b,1!ts$SENQ!$0c&Dk!s>%8_O2SEO!$0c>!#6I'fL!$<}~!$<},!$0a3!#y9%NO2SEP!uB$Q!$0V&!$0K$EP!v\%!#Vg6d!{L1!$qi'!#yS/`Q20QCPQCP!-Ze&QC!%9I$!|Z$D]!#y;~!#y;?!$It'dO1O1SEQ!#yD~!#yD8CP!#y>'!s1$!$nK/CPO2SERQ1[!sN'SES!#gL$!s<,AO2SET!#y7$ERQES!s+$TQ:D!s/$R!#y7%ER!#y7D!wk$!#y'%CP!$F7~!$F7H!#:@W;6!#mT/!#:@D!%A|-kO2SEUO2Q!-/^0!yB/fO1!%&l'!sq$!#h~~!#h~e!#h]$<NO2!}~%!#i-Be!#i-AfO4eQ!-/i$CR!-/i4!s$,!-,q+!s_$!--U'CrO3O4SEVeQEVQ!-/i1TQD^O!-/i&C!-/W&!$~m'!%#M'!%$Q'!%%%'!%%T'!%%|'!%&a'CTQ<!+^P3O3SEW!-/i0TQD^QEWO4SEXeQEXQ!-/d1W!-/d$EY!-/d=W!-/d$EZ!-/d$E[!sG6HO2SE\!&9c$E]!sG6JO2SE^!-/d2E_!sQ5<BO2SE`!--x%R!sN%a!sN6!tc$b!sN&!u0$SEc!+_+$EdO2SEeO2SEfO2SEgO2fLQ<:QE[QEg!-/S$E]QEf!-/S$E_QEefC!s1$aQEdp+05J!s4$c!-/H%I!+pm1SEh!t`,!v\$Q!$[Q'W!$[Qb!'XKO!$C<$!$[Q@TO1O1!$[NNEi!-/n5EZ!u]&EiQ!-/f4E\!sD-!sb5^!sD-!-/V3!x\$!sD'!-/N3!xR$!sD'!-/F9EjeQEjeQ<SQEi!y6&VO3SEkeQEkQ<:Q!-&8$!-%o$!-%T$!-%84SO2SEl!$Y>%S!-$$$EmO2SE!-$$3TO2SE!-$$&T!sQ&pO2SEq!sQ/!x#&!%=&$ErQ!%&<'U!-%0&EsO2SEt!t-3RO2SEu!t-&RQ<!t%$vO2SEw!sQ24!t%$x!#RM%1Q1KQ<YO1SEyO2SEzO2SE!9T}$!$6h3<[O2SE|O2SE!2W70CLO2SE~Q1[QCLQ@AO2SF0O2SF1!|m%F2O2SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9O2SF:!-#9@U!%3$%F;O1SF<!tL&3rQF!3J8$F=!%3$w!+hQ%F>Q=Y!%2v+Be!#Wo0SF?Q4UQ!#Uy%SF!6\z&EH!$F@-D\!s\3A!'rH%!,+$&!+f'+9!#G8~!#G85F<Q!v`tF>QF?QF@Q!u^,@Q!,x_1!u^~!u^7O4SF!,1H$`QF:Q!,xh'!uu~!uu/HQ!,u62=!xV~!xV~!xVCKQ=Lf0Q!,r,,=!xW~!xW:C!xN$bQF9Q!,r6'!uv~!uv/!,r<7_!xZ~!xZ~!xZCNQ!,o95_!x]~!x]:!-KR$dQF8Q!,oB'!x]~!x]7!,oH0e!x^~!x^~!x^CRQ!,l_6e!x_~!x_:EQ<:QEnQF7!s/$lQEm!x_~!x_7!#BQ$eQ1!,ln%ep+05V!xe~!xe~!xeCWQ!,j:0eO2SFF!ul~!ul@O4SFG!xe$qQF6!s/$oQEp!xn~!xn8Wp+05!0wI%!&w5$SFH!s:$p+05X!v2~!v26SFI!uv~!uv-!$4BS!%K'%9!%K'/FJ!sM&!s/~!s/~!s/~!$4JiSFK!#ap'!%I6a!$i^$!$&mK!$4`E!%GLC!%G0f!%FiD!%F/~!%F/+!%D{f!,p\,!,o-6!$,e~!,o8B!s%&[!6~X%DJQDKQDLQDM!$,+%DSQDVQDXQD!%@Q&bO2Q1[f<!#X#$FL!$+#O!s+A!$+Ea!#=m&4C!%@<$FM!$+?5CO!,5#%FN!$+?6!2x_$4C!#8g+p+05!'5?$fEfIfJfKfOp!6>/%29p+04!s'$=p!2,z%!0PY$WOG!x-$!#<C~!#<C/Q<:QEtQF5!s/$rQEs!#9H~!#9H5!yw?!#4}O!%V`D!#4S~!#4S~!#4S~!#4Sb!%QL-4!#4S~!#4S9!$;:MI!#4VBVQ1YfFO2QDW!#4L~!#4LPp!$9k&FHQ!#4H'!#43@!#Ee'd!#4=+!#43NX!$9M~!$9M4p+05E!#48%wQF!s/%uQEv!#IR~!#IR-`Q!,qu&d!uz$!$6d~!$6d4!u\~!u\0bQ!,p$&!u\$L!$9B~!$9B6SFO!xH${QF3!s/$xQEz!#N}~!#N}5FM!|/'4D!#Tc~!#Tc~!#Tc>p!+iSZ!$L}9=5QDsO!,p/UEy!,p/Q!#7`&Vf1QC!:QG%1!sm$!#6G3d!#W;,4C!131$!xA~!xA<O4SFP!{0$}QF2Q<:Q71QE|!#ba~!#ba62!$J^-1i!{=~!{=~!{=D!#=yG!#SV$!$dG+qQ!%-e+FQ!#Su&!s/~!s/~!s/~!$dGq!%1;f!$cff!$b/D!%-r[DCQ!%-/aE!$`Mx!03c$!$b/O!03c,!t`Z!06XB!$a]$!t6O!$a]93!%/6H!$bC;!$|c9>!$|c0!#LyC=?!#LW~!#LW>i3W4__p5!s4$W!#5mJ!%0K'EFQ!%/{$<O2SFRQ1Vf!/[;$lf5Q5@f9!%0P4DNf@O2!#M>%1!%0S/=O2!:bC$VQDWfFO2QEG!#[%%[!$`E~!$`EX!s+$Wf0QFM!%0k&1!#Ma6!%0n2!#Mk-d!$Z%+!#Mc1!6j,$!#Mh1A!#Mm+!%t'~!%t',!#Zu/F1!,;K%E~QF0!#v#~!#v#7!$>`+gO1O1SF!9{l$QFSp+05T!#HM~!#HM~!#HM~!#HM5;5!#HMV@A!#HM]E!9mL%1!sm$!#HM<QFS!x=~!x=@!-9H9O!,&82!-9G'!+[N~!+[N4p+04!$GN&!$G]1CL!$GQNFT!-9^$F!wY%QFU!-8;9FT!-9^$F!9s3$QFV!sO>PO2SF!'It%FW!-9^9FT!-9^$F!9os$QFX!sx>RO2SF!9cV$QFY!-8d9FT!-9^$F!9db$QFZ!sO>TO2SF!9f]$QF[!sO>WO2SF!9ar$QF\!-9^9FT!-9^$F!9U}$QF]!#QX$!sO7?vO2SF!9W1$QF^!ul=?wO2SF!9Y+$QF_!}'%!-:X8O2O2SF`eQF`eQ=rQF!yZ$!+w_m!+o;+hQEyO4SFa!s@3?v!-:`$Fb!s@4!+vt$SFc!+or;SFdO2SFeeQFeQ>1Q!-9<'!+_y~!+_y4p!3Ud$!|g7!#9d'V!$QFQ!-9\$FfeQFfQ<:!-5u+X!uY&Z!uYcU!s1,V!uY0W!v#943!uYBW!$SyRFgQ!-86'CS!-9H$FhO4SFiQ!-8`-XQFgQ>;O4SFj!s?5!si,!-:3%FkO4SFl!si6?O4SFm!$O7%nO2SFo!-9+/!4\w%8!9pF$!$N|5W!$N|&pO1SFq!s^&3rQF!$y%$Fr!#=cq!$N|$!'MF%Fs!t?%!s9$!&Z~-B!8$H2FtQ4UQ!&9~&F!&\w&D[!%nH:DO!%nH6SFv!&U5+!,a@&SF!1#F&!s>+!&U57b!&U58Fx!#?v[!-9XYDg!-9XQ!to&!-9U01eO2!#?^9!$RM+;O3SFy!sx$!#Dq~!#Dq/qQ!z4tFsQFtQFuQFvQFwQ!wy_!,PmI!,HF$!,P_Q!wn'BQ1WQ?!:4z$!wg9y!wg0z!sq$!#DC~!#DC1!$^X'lQ;JQFg!&%$$F{!yk&!sD$lQF{!84z%!-0c+FgQCS!-0c5FhO3!,Fa+XQFg!,Fa+FhO3SF|!,Fa$FgQF|!,Fa4FieQ<:QFjQFoQ!-9H1T!-9H3T!-9H,!z,~!z,,!-9N-fp!$aQ$!vl$!|c~!|c~!|c:Q>_Q!-87&!u\$N!#uS~!#uS8}!z[7XO2SF~!-8@0F~!-8@3Fg!-8@/!-82-!#<]$c!zB+!-7|6Fj!zB%lQFn!#<r,`!tA+!#@A'Cb!z<~!z<5!#:>~!#:>,!%-E+!#:3WEO!#5C9!$Tl1g!#Wy~!#Wy6!wi~!wifQ!wiI!%3s$!#:-YTQ1WQEN!#:-<!$Vr1g!#WM~!#WM8!~S4<NO2SG0!%2D%!}8&G0!}2,!#:0,!-Cm6Fk!#:0=kO3SG1!~l+G1!~l6l!~l%m!#aT%!-C:$!,x,4XQ!-Bz/G2!#:2~!#:2/>oQ!->p-;O2SG!|i~!|i6!->v$G2Q>u!,qp+X!-=Y%!u{~!u{/wQ>xQ!#Fa~!#Fa~!#Fa>Q>zQ>{Q!#DK~!#DK4!,n4%!-7,$Af1Q!-31:!2o;$2SG4O1SG5!}t&3rQG!3}$$G6!#Q/w!'ui$SG7QFF!'+}2g!'+}6G8!'+}/EO2SG!'VS$SG!#=y&G9!#Q<:G!#Q<8G;!#Q<+c!#Q<&G!$|&&!s>+!#Q<7e!#Q<8G=!#tI/!#9?2!%cg$;]!%cr33!&1{+3!&yQ1G>!#9sB!-3M,!#~}:A!#y=Y!#?VE:!'k%'!#yg95!#yg/?FO8O8SG?!#y6S!%vy-CQ?HQ!'JR$CEf!->t%1Wf3f!,v^$f4Q1lf3Q6!'[C$!wk2@!#<+3!#vk-d!$RA'!'{c$!s0%!-4P$D!-4P%BfOp+04IO7SG!1#3}!s+$!~80!s+$!,p37SGB!#f5/!#O`$29O2SGC!#Os-!-4YCXQ1PQGCO1Q!-4D:!#HV$!-4D,!-46-!sC$!-4$&!s1%!#=,4m!,or-Q!,om'!sb$!,oG$FhQ!,ob1Fk!s8'?Q!,oZ,GDO4SGEeQGEQ!,oU+!,Q>&!,kx:!s/A!,l;-!t5'!#d/$!,kL%!,l60!,l'0?}!s4/!,kv$CZO2SGG!s?6eO2Q!,l#+O3SGHQ<VQFdQGDp!,+0,!#eaU!,?VOp!48N$!#ea?X!#eaDSGI!,lI5YQ2NQ!,lD%kO1SGJQ!,gh'!,lD1]!s4+!,lD'!,l<'!,l4'!,l+'!,k|'!,kt=Ce!s/'\!s/%g04SdQ9U!&Kc$!sB&_Q!,hhAGKQ@?Q?!#n^'!#o3i!#nz'!#ni'FcQ!,^a6O3O!,^e&CSQ!,^e1C!,^n-!,^e&SGL!s],!,^W-!'Fh$4!s=39!s=&@F!s[$GLQ!,\PC<NQ8_!,\P&Ce!,]'I1e!sY+Z!sY5@L!,_3$@MO3SG!,];&GNQEWQ4;Q!,\~3!s@$O4SGOO!,\~%Q!,\y1GFQGHQ!,\t'Fd!#A>%GIO2QGD!,\t/GO!,\t$Q!,Y,<!,F_~!,F_>p+045Q!}Y8@p!#p0NGPQ@^QGNO1SGQ!,Y77Q@`Q@aQGQO2!,X{&GR!%D4%@cQ@wO3SG!%eQ-!,G72GPQG!,<:,!,Fu+!,Jm&GPQ@e!tR&TO!+v[%GP!sd%@h!s@&UO!,XAN]!wUcX!s1,Y!wU0Z!w{946!wU9!#60'Z!#tkRGVQ!wY0!w</!%N-$!6[}%SGW!wE<[QGV!wE/!'^m,!6a|%5!6a|$SGX!w_5VQ!wW-V!sv&!wO9!'`2>!,Av,1Q8l!+p'&G!37@%!,XM/!9s+$SGZQ!,IJ-!sC,!z>$[Q!,HW'A!,TeM!,EO~!,EO4p!4G9$!y'@\!y'T\!y'=@~O3SG]!xz<]QG\!}A0y!x`5\!x`/\!s\&!x`3!vs0!,Eo~!,Eo4p+049!vs9@{!vgP^QGQ!,UD,!vg+2yQA6O3SG_!vg<^QG^!vg/!,FO,!,Ty&G^!vg/^!s\&!vg1!|A?A:Q!|,1GZQ!,Cs-G[Q!,Br'!,BF<!,Pk-b!wnc]!s1,^!wn0_!sL/\!wn,;!wn9!{c+_!$-0RGQ!,Q6,!ww+A2QA?O3SG`!ww<!,DZ~!,DZ<p+04<!uzB`!~_Ta!z80!,Dz+!,QP&Ga!z8/a!uu%!z83!va3!,QG&!34q%SGb!vj<!,ES~!,ES<p+04=!vj9A<!v^Pc!v^0!,EM+!,QA&Gc!v^/c!ui%!v^0!}n@H!}n6K!}n1!'q:&!,AD<!,M3$!we,!,M&&!4tK%SGd!we<e!,?\~!,?\;p!4M[$!we7EQ!wePe!we0!,B2+!,MA&Ge!we/e!ui%!we1!v,/f!,>Z~!,>Z;p+04A!v,9AJ!v,Pf!v,0!,A0+!,M;&Gf!v,/f!ui%!v,-!zj@[!zj51!,%7Tf1QA!7a08!,'T02dQ!,'2,2gQ!,&g-SGg!|30!tVZ}!'ym&Gh!su&!'ym1!,%t3Gi!#<'>!y]'h!y]&j!y]ce!s1,f!y]0g!sL/d!y],C!y]9FS!#<#O!yZ-!,3N+!,Km0k!uQcf!s1,g!uQ0h!uw94D!uQ9!#;b'h!#;bSj!{s/!,%@%!{s0!uy%!,<Z+!,Ks$kO1SGkQA!6T%$O3SGl!,K:2!sY2!,%_~!,%_=p+04E!vT9Av!vHPmQGJ!vH+mp!{A$@?!vH4^!um+>QGkQB!2y7$!|Q'!,JO$Gl!,JO/lQGk!,JO&kO!,JO1l!,%S'GkO!,%S/!}X%!,JL%k!,JL,k!,JL$GkO3!,$w%Gk!~'$!#R-2!8UH%5!8UH$SGn!u2+!,JI$!sB%!,2:1!8Th$3SG!xj'!xe$n!#Q^%!,Ix6!5&h%5!5&h$SGp!t5+?Q8l!t6&l!t63k!t6'q!w$'!,IUG6!6[\%5!tm%SGr!#7Ye6!6ZZ'5!'yn&!6ZZ$G!5XtC5!6ZZ%SGt!#8%1!+3f4nO2O1SGuO!+3i9o!sM0!:K:,SGw!#8Z`!uW%jQG!5Xu+!t<'!6Z[-SGx!#8s81Ip+06!6Z^5SGy!#8|8!,IdA60!x5&n!x5&z!yK+A!#X_+!vp%!,IE$!xFX0!xF+!5&t%5n!xF%{!xF%!,I,-!,H{1n!xF'|!xF/!,Ht7mO2SG}O!+91+!,Hm1n!w0,1SG!::g'SH0O2SH1!xIb0!xI&{!xI,!t?&lO2SH!t7$3O<QA!s5$4!xO6!,HO&62!xO6H5!xO1QGoQ!,HR'!#3Y-Q8lQ!#3;'!v{$n!w~[5o!#3<%n!#3<2m!#3<%H6!xF&m!s?/SH7O<SH8!tL$!,GO,!,GE1!<zi$H9O1SH:O3SH;!sQ-!,G>6!8a;%SH<!sL'!,G40m!sM-SH=O3SH>O2SH?O2SH@O2SH!$iv'SHB!xX[5oQH6Q2jQH7!xY,!tI&kO2SHCO2SHDO<Q!,G&,HE!xY0!,Fy&6!8as5SHFO2SHGO2SHH!,Fv,HHQ!,Fq=o!,FqJ!s/%t!,Fz,O3SHIp+05c!,F|,HBQHGQGZ!s2$8QHAQ!,CMco!ya$!yD2!,CM%eQ?<OCSHJ!uc$tQH@Q!,CF660!#@ebk!s1,l!#@e/m!sL/j!#@e+I!#@e8H9!#@eNHKQBDQGKQ2!5Um$!,CR$]O1SHLQ!,CK'HLO2!,CH-HL!#?A'HLQ!,A:-^O!,CE5HLQ2^!'?Z&]!#@p1HL!,CE+^O!,CE5!s3$q!x]$;QH?!,CF2!u8,!3hD$1QH:Q!,C<'H:!u0$H;!#A@&|!t}/Gt!t}+!sU%G|O2!,CA%!tE-<QH>!tE'x!tE4c!vW,!$Sb$!~z,!~N%Mf=Q2cO1!ta'M!vk/xQHM!vk+!si+m!si-SHNO1!u+0u!u+'g04U!+b-$!sb%PQHNQG}!+8\&!#d+'P!$d$7!#:`$2SHOO!,,;,H!+P=$!$9qu69!'S3069!+?w36;!$9x5!$9u/YO2SH!<-9$!s_&HP!$9r:[!$9r7!$9o'67!$9?%!$9l-67!$9l869!$9l7!w-$!&Z4@!$KZ?DQ4jQ!'/3'!&W`M!|Q%1lf0f1O2Q?:O3!$6R-!&_s,p+06?O!$W,~!$W,48QAh!|S-!|J&z!|J4f!}i'=f=Q2f!|2,=!}m%>!}m'~!{g0v!}m3~O2QAi!t@,!$54&!sL$r!}{$EQHFQG[!,Y'&WQ!,Y'-BQ44!,Y'0!s`$!,X~$!s~$Q44Q!,XvV6!#M_&o!#@92n!#@9&QQ!#B^'!,X`+!tN$pQ!,P5'QBOf1QHI!,P0-!sJ$!,P&%!%$$-!sh$!,Ox%!s+$!,Op%!s+$v!,NgGw!sLH!,O[i!s+$!$KF$!$Hy${!s+$|!s+$}!s+$~!#_}>CJ!#OJ4!+Yn-G[Q!+Xc'!+X:<ei3X2LbpB013X!-a\$!+^W&Q!#A{$P!+XI~!+XIT>!#=tDRO3SHS!+WqH!1\j&!&Sd+!+Vt-WQ!+Vo,H!+X+-!2v@&CZO4SHU!$2,'3SHVO3SHWO3SHXO3SHYO3SHZO3SH[O3SH\O3SH]!+T8ZCsQC}Q!+Nt8D2QD4Q!+Lc~!+Lc5!'Wp0!#7M&!s%4!%L<$!2`He!s/~!s/W:_!zL5!s$ASH^!%pDN!%oz~!%oz~!%oz~!%oz$;7!%IW~!%IW3!%I=GFQEEQEFQFRQE5!&pd+7!'&H$<!$M'&f<!+@W$!3yW$H_!sP&DQ!sI06zO2!''_%H`Q!%Ic$BO2SHaQ!''#$:O2SHbQ1[f:!+?D+!=TG$f;O!#}V%DW!%Ik$1!+?Kr!%Ima!'SN$!'SK8!+>^E!+>\R!%}N~!%}N+!&iSd!#<G$!+>P~!+>P:!0GL4!#<G3c!$~-$Hd!+=xDHc!+=x@HR!+=x/HSQ9YQH\Q!+5[HHd!+5[DHc!$xO$He!tS@Y!tS1]QH[Q!+301HR!sp&f!s4'!+30'Hg!'%f3HR!+30/HSQ9`QH!wC$3!sz1_O2QHg!+301HR!+30/HSQ9eQHY!+7?~!+7?-dQ;iQ!+/7~!+/7>Hf!+/7-HR!z,&h!0?g0Hh!sL+Hf!+/18HR!2<g/HSQCUQHXQ!'{0HHe!'{0DHc!'{0@HR!'{0/HSQCWQHW!'{01HR!'{0$!y]9!'{0-HSQHTQHV!%OD$!v<&U!'XI$HR!&j:$!tP4HT!sg1!#E}'!#EU/!23L,RO1!s0,f>Q!23L-!+rg0!s9$S!'{9~!'{9A!tP%!+pU~!+pU7Q!23X'RO!23X2!+pO6!s?'O2SHiQ1[!sc2SHj!#==$!sC4AO2SHk!'%?$HiQHj!s+$kQ:D!s/$i!'%?%HiO!23XI!xJ0!#^k&!tm,!+He~!+HeG{Q!20],!-J]%TO!'#{~!'#{kHd!20cDHc!'i{@HRQHU!'#s+HS!'#s6!'#k-HRQ!#QE%VQH]O3O4SHleQHl!'#k4Hc!'#k'H!#RF&!#R+'!'#G-!2/u&O3SHm!'#42HcQHmO4SHneQHnQ!&{L~!&{LU!/Tb4!#@M3o!&zw>Ho!&zw>Ho!&zw>Ho!&zw>Ho!&zw>Ho!&zw;HpeQHpeQ<SQHop!&zw+HqeQHqQ!&zw=!&zR$!&z,$!&yV$!&y1$!&x\'!#4L-!&z?$Hr!#4/+U!1xQ&HsO2SHt!%P7$HuO2SHvO2SHwO2SHxO2SHyO2SHzO2SH{O2SH|O2Q!&qG'H|Q!&kz'H{Q!&fO'HzQ!&`z'HyQ!&[>'HxQ!&[>+I!&F#~!&F#Q!#Ta~!#Ta~!#Ta~!#TaV!sj;!&S2N!sj;!%~H9GQ!1CxC!#V9~!'ZWW!#VB-H_QH`QHaQ!#U?$<!#U?&fFQ1Wf;!'Y:$Q!&Sv~!&SvRp!&FP&!#uH&5fO2!&FZJ!#85%!&Sg0!&SeLp+!&F]~!&F]7!&Sj'HwQ!&Sj~!&Sj=!#4f~!#4f~!#4f~!#4fo!1EH0!#36~!#bIZ!#3,/!#a'$Wf<!'eh&N!~v~!~vL!&'b$!&R?[!&R=M!2a#$!%56~!%56-!&R=/HvQ!&Lv'HuQ!&Do$Ht!%IB%HrQHs!&'p~!&'p9d!vc&!1>;-!#6a%U!&'o~!&'o~!&'o>Q=dQ!1;i3gO1!us~!usG!&%M;!#Hc/!&%K~!&%KC!/]d4!#M\3}!&%&$H~O2Q1[QH~!%|q9H}!&%&$I!4h3%I0!sO>PO2SI!,,/$QI1!&%&9H}!&%&$I2!sO&2!sx>RO2SI3!sO&3!&$09H}!&%&$I!0:C%I4!sO>TO2SI!,{g%I5!sO>WO2SI!:_7%I6!&%&9H}!&%&$I7!sO&7!&%&9H}!&%&$I8!sO&8!1<3>O2SI9eQI9eQ=rQH}Q!%8Jy!&$F-8@O4SI:!&$+9SI;O2SI<eQI<!&$&~!&$&G!/`n4!$cJ2=}O2SI=eQI=Q!&#U~!&#UT!#4i$!sL$!$F%<!}c1I>Q>9O4SI?Q!%~C0I>!&#-$I@!s?6?O4SIA!s?6BO4SIB!#Ud$ICO2SID!%~u$>FQ>G!%WE~!%WE-PQ>Q!%Yp~!%Yp~!%YpATQ>VQ!%w=~!%w=FI>!#q-$IE!#q-0IE!11o,IF!%d6%I>!11j/>[!%Mn-I>Q!11I&!s1%!%Mn3I?eQ<:QI@QIDQ!%q<4I>!#vy$IG!%q<0IG!%q<3I>!%q<=I>!%q<'!s1%!tW5!0\I$IAQICQ!%QP4I!>/1$SIH!v-/!%QPHIH!%QP?I>!%QP=I>!%QP'!s1%!u/5A!u/%B!#E;%!0^?$!0DK4XQ!0^+/II!%gW~!%gW/?VQ?YQ!%gJ~!%gJ8?QQIIQ!0Z<-X!#uD%!un~!un/[Q?\!#4X~!#4X~!#4X@?^Q?_!%gJ~!%gJ=a!%gJ'gQ?dQG5Q!%fssG7QG8QG:QG;QG<Q!%dSA!%cwE!-Q:+!%a~djQ!%aFBQ!%`q~!%`qN!#6D51jO2SIJO2QI!7;6%!#4Y61PQIJO1Q!0Qn:!#64$!0Qn,!0Q`-!#64$n!#64+!0QR5IB!%`^:I>Q?rO4SIKeQIK!%`/=?zO3SI!3aO$!%_KSGG!%_&,SIMQ<VQI;!0L'%!%_$~!%_$4!/wI4O3SIN!%^S=@4Q@;Q!0E^-!$L;$@>QCZ!0E}&@?O3SIOQ?!#J~'!#KJrI:!%\e9Q@DQ!0;<'!%ZG/K!%Z^$GMO3O9SIPQHm!%Z@7!s@$O4SI!08@'!%Z@2ILQIM!%Z@+I;!$a_%IN!0864IQ!%Z@~!%Z@e!/yj4!#Jh3RQ@^QIPO1SIS!%Yw>ISO2!%Yw&ITQ!%Yi?IRQIP!%Yi>IRQ@e!tD&UO!%+v%IRp!%Yi&!s@%V!%Yi~!%Yim!#O#$Z!#O#OWQ!w50ITQ!%Y<?IW!vp/!%Xz5IWQ!vh-W!s\&!v`9QA1!%WC~!%WCLA!vFEX!vF5!%V`>IX!z80!%V`4IX!vF/!-+8$!vF5Q!%V`~!%V`F!/uB4!v84YQIS!%V?,ITQ!%V1?IY!v8/!%V15IY!v8/Y!s\&!v81QAA!%U&~!%U&L!}%%_!}%NQIS!%Tl,ITQ!%T^~!%T^]!/r'4!xh4Z!x80!%T14IZ!x8/!t>$a!x84!u~,!%Sr~!%Sr\!/r84!u~4[!u~0!%SQ4I[!u~/[!uH%!u~0QAO!%RJ$ITQ!%R3~!%R3]!/jZ4!u~4\!u~0!%Qj4I\!u~/\!uH%!u~1!%Qj~!%QjN!/i74!ud4]!ud0!%QI4I]!ud/]!uH%!ud-!%QIA!/cE3!%P$-@qQ!%O@'!%Nx~!%Nxn!#xt+!#6%LP!%Nn~!%Nnb!uG%h!uGNSI^!y&/^p+05i!y&1!uc%!%M}-ASQA!%GT&SI_!%NP~!%NPbBB!uwD`!/rW,I`p!zP$IO!%N/?ASQB!7,h$!%N/0I_QAYQ!/pH7!%Lc3QG!/`-6!7K2$5!7K2$3SIa!t4+!/oe6!%LQ0n!s|$q!/XY,`O!/ny+!%LE>Gr!~;6w!~;1!%H`&!%H7OGzQ!/jG&!/j''!%E?-@qQ!%D8'!%Cg3IaQ!%Cg9nQ!v7+Q!%Cg'!/dwWoQATQH6!vR,HC!w?%bQH7O<Q!%Ag,I!u7%!/b%VoQIbQHDO<SId!%AK-IeQHFO2SIfO2SIg!%@z,Ig!%@zB!/`>$!%@@-IcQIfQ@nQB;!%,\_QHQ!v--!zG$QG{O<QH0!%,P5<:Q!u=$!/_'%!uW$Q!/^~]oQH6QH7QHCQ8ZQHJ!/]p0!%AK~!%AKV!}l%m!#6pOhQ!/]e%BFQBGQBHO6QBIQB!-ft$!/\#3IhQ!/[t'QBLQ!/[b&!/[9-!wR$rQ!/ZV0!sE$!%1U~!%1U~!%1UX!#4t3!%1U-@q!%1UGp!%1O'n2002!%7R$0102!u,$!s'$i3Y2b!-ke$!#gC$ni3Z3Hs!u,$3Z!s+$!/[=Yi!/[=&Ii!/[=OIi!/[=:Ii!/[=L!ur$2!ur$1!uq$12!uq&12o1112!-#f$!#l7$!;YiI5M!#dz%K!u1$!uo/Op+05!|i$Jp+05I!5UALCO!5UA1!<S_%5JO1O2O2SI!5;=[M!%ZJ'!<KK%5KO1O2SI!6?]C!;S|'!$]L,!%_g7JO!-lO=K!sJ0!wq,!xD2!5;:[!uV$jQI!6?]+!tA'I!t9$!0&IDO!0&IJO2ei3[3A!/;W%[i3\3Z9!s3%\i3]3C!s@&]i3^3C!<#:$3^i3_3C6!s3%_i3`3C5!sM%`!s+%i3a3P1!-Gm$ai3b2P9!s2$b!#3h'0!#468i3c2P!tj$3c!#4<6!sR1d2P!t2%d!sR?2!sR$e2UO!tk$ei3f4UPB!/=/$fi3g4UST8!s4$gi3h3US!s3%hi3i3FR!-x,$ii3j3Pzf!s3$ji3k3Pza!s3$ki3l3Pi!}$$3li3m5Pstrm!s5$mi3n2PS!s2$ni3o3MO!s?%oi3p1T!s1$pi3q3MZ!s>%q!s9'r3_H!vR%ri3s3HGR!s3$si3t3_H!ul%t!v@Eu3_H!-LJ$u!sSEv3_H6!sS$v!sSEw3_H!'U'$w!sSC!xcEx3_H!-Mk$x!sSEy3_H3!sS$y!sSEz3_H!yf%z!sSE{3_H1!sS${!uwE|3_!/kF%|!sSC!s+$r!zbE}3Hfl!xp$}i3~3HIN!t-$~i404HOUTpB0140!u>D415H!zA%0141!u@D423HPB!sS$2!sSE33HHD!sS$3!sSE43HPV!sS$4!sSE52HW!sR$5!sRE62HS!sR$6!sRE73Hsp!sS$7!sS=i482RFpB2148i492Ch!s2$9i4:2Cp!s2$:i4;2Cw!s2$;i4<3Hol!s}$<i4=3Hao!s3$=!weE>4Eout!sT$>!sTE?3Ein!sS$?!ubE@2Lh!sR$@!sREA2L!v5%A!sREB2Lw!sR$B!{+D4C2HC!sR$!s+$3yi4D2MF!s8$D!|8G!}`-!sL?!}YE4E3HR!tY%E!sSC!wNCp!~G1!sL>!~G-!xB<F2Zs!tf$F!sxG49!v/G4:!sLH;!x/C!v{%i4G2MP!sX$G!w/EH2M!}E%H!x%H!#6/Ci4I4Hpb!s4$4I!szG!#6]@!sz%J3Har!sy$J!sSEK3Hsc!sS$K!sS'1!{Y<L4El!4iA$4Li4M3Eh!s3%M!xyEN3Ew!sS%N!sS=i4O3HS3!sM$Oi4P3HRZ!s3$P!t/EQ2H!#8'$Q!u>+0!u>;R4AG!#C1$4Ri4S3AG!t5%S!vNET3AG!xr%T!yxCi4U5Wlbs!s5$4Ui4V5E!5Xr$214!$7D$Ki4W5R!s;+WpB213!t:%ri4X2AG!t9$X!t9EY4_H12!sT$Yi4Z3Rh!xD%Z!vXCpB0130!uoE[4_H11!sz$[!sTE\4_H1!{>%\!|:Hr!sLHt!sLHu!sLHv!sLHw!sLHx!sLHy!sLH!#8eipB!#C9h!x>%]2G8pB014]!sRE^2G!y>%^!sRE_2G!y<%_!sR?!{I%`3Had!sS$`i4a3Hgz!s3$ai4b2H!{T%bi4c3Hpb!s3$ci4d2H!s2%di4e2GA!s2$ei4f2G!#;w$fi4g2E!|t%gi4h3P2!t^%hi4i3P2!u?%ii4j3HR!sM%ji4k3HDI!s3$ki4l1!#?q$li4m1!s|%mi4n1N!s1$ni4o1E!s1$oi4p1!sj%pi4q1!u%%qi4r3beg!s3$ri4s1Y!s1$!%i]$]i4t2m!tT%ti4u4reg!#6E$uo").
Qed.

(** + 0x918 (back from the crc32_z call with a0 = the crc): adler := a0, gzindex += copy (s5), flush_pending
    (ra := + 0x930) *)
Lemma t1_crcret : forall regs m1 m Y v c,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> getr regs 21 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x918)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ HREGS R
    /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x930)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (21, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** zlib 1.4 (                  ): + 0x930 (back from the first trip's flush; s5 = the copy, s3 = left) and + 0x9d0
    (a loop trip's; s4 = the copy, s3 = left): pending output left -> + 0xf1c; else left -= copy (s3), s4 :=
    pending_buf_size; more than a buffer left -> the loop body at + 0x944; else s4 := 0 (+ 0x9e4: beg = pending = 0),
    the final copy at + 0x9e8 *)
Definition fret_pc (Y : deflate_state) (lft : Z) : word :=
  if negb (ds_pending Y =? 0) then ((waddr! (AddrU.f_deflate + 0xf1c)) : word)
  else if ds_pending_buf_size Y <? lft then ((waddr! (AddrU.f_deflate + 0x944)) : word)
  else ((waddr! (AddrU.f_deflate + 0x9e8)) : word).

Lemma t1_fret : forall regs m1 m Y c lft,
  DI m1 m Y -> HREGS regs -> getr regs 21 = zw c -> getr regs 19 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x930)) : word) m s6u_rom) (mkst R (fret_pc Y (lft - c)) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y = 0 -> getr R 19 = zw (lft - c)
        /\ (ds_pending_buf_size Y < lft - c -> getr R 20 = zw (ds_pending_buf_size Y))
        /\ (lft - c <= ds_pending_buf_size Y -> getr R 20 = zw 0))
    /\ (forall r : reg, reg_in r [10; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c lft HDI HRG P21 P19 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|];
              split; [intros _; (reg1 HR Hfr) | intros Hc'; lia]|].
      (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|]; split; [intros Hc'; lia | intros _; (reg1 HR Hfr)]|].
      (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

(** + 0x944, the loop body (pending = 0; zlib 1.4: s4 = pending_buf_size = the copy): memcpy(pending_buf, extra +
    gzindex, s4) (ra := + 0x980) *)
Lemma lp_copy : forall regs m1 m Y c G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> gzh_extra h = Some l -> ds_pending Y = 0 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= c < 2 ^ 31 ->
  ds_gzindex Y <= Z.land (gzh_extra_len h) 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x980)) : word) /\ getr R 10 = zw (PB + ds_pending Y)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw c
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c G E N C h l HDI HRG P19 EG GC GA EX Hp0 Hgz Hc Hgn.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending_buf C16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
    [false; false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 64); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63)]
    [c; G; E; ds_gzindex Y; PB].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.

(** + 0x980 (back from the loop's memcpy; s4 = the copy): pending := pending_buf_size; HCRC_UPDATE(0)'s crc32_z call
    (ra := + 0x9dc); else gzindex += copy and flush_pending (ra := + 0x9f8) *)
Definition lpa_pc (h : gz_header) : word :=
  if negb (gzh_hcrc h =? 0) then ((waddr! AddrU.f_crc32_z) : word) else ((waddr! AddrU.f_flush_pending) : word).

Lemma lp_a : forall regs m1 m Y c G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 < ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x980)) : word) m s6u_rom) (mkst R (lpa_pc h) M s6u_rom)
    /\ HREGS R
    /\ (gzh_hcrc h <> 0 ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x9b4)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + 0) /\ getr R 12 = zw (ds_pending_buf_size Y - 0))
    /\ (gzh_hcrc h = 0 ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x9d0)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c G E N C h HDI HRG P19 EG GC GA Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold lpa_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
      [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 16)]
      [c; ds_pending_buf_size Y; G; ds_gzindex Y].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; exfalso; exact (Hc' H0)|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
      [false; false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
      [c; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

(** + 0x9b4 (back from the loop's crc32_z call with a0 = the crc): adler := a0, gzindex += copy (s4), flush_pending
    (ra := + 0x9f8) *)
Lemma lp_crcret : forall regs m1 m Y v c,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> getr regs 20 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x9b4)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ HREGS R
    /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x9d0)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (20, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

Lemma lp_fret : forall regs m1 m Y c lft,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c -> getr regs 19 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x9d0)) : word) m s6u_rom) (mkst R (fret_pc Y (lft - c)) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y = 0 -> getr R 19 = zw (lft - c)
        /\ (ds_pending_buf_size Y < lft - c -> getr R 20 = zw (ds_pending_buf_size Y))
        /\ (lft - c <= ds_pending_buf_size Y -> getr R 20 = zw 0))
    /\ (forall r : reg, reg_in r [10; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c lft HDI HRG P20 P19 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|];
              split; [intros _; (reg1 HR Hfr) | intros Hc'; lia]|].
      (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|]; split; [intros Hc'; lia | intros _; (reg1 HR Hfr)]|].
      (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

(** + 0x9e8, the final copy (s3 = left, s4 = beg = pending): memcpy(pending_buf + beg, extra + gzindex, left)
    (ra := + 0xa3c) *)
Lemma fin_a : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= beg < 2 ^ 31 -> 0 <= lft < 2 ^ 16 -> 0 <= ds_gzindex Y < 2 ^ 16 -> ds_gzindex Y <= Z.land (gzh_extra_len h) 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x9e8)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xa3c)) : word) /\ getr R 10 = zw (PB + beg)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw lft
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P20 P21 EG GC GA EX Hb Hl Hgz Hgn.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending_buf C16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (19, EVar 36%nat); (20, EVar 37%nat)]
    100%nat [false; false; false; false; false; false]
    [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
    [(36%nat, 2 ^ 16); (37%nat, 2 ^ 31); (38%nat, 2 ^ 63); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 64); (41%nat, 2 ^ 16)]
    [lft; beg; PB; G; E; ds_gzindex Y].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.

(** + 0xa3c (back from the final memcpy; s3 = left, s4 = beg): pending += left (s3 := pending); HCRC_UPDATE(beg)'s
    crc32_z call (ra := + 0xa8c); else gzindex := 0, status := NAME_STATE, + 0xa9c *)
Definition finb_pc (h : gz_header) (Y : deflate_state) (beg lft : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) then ((waddr! AddrU.f_crc32_z) : word)
  else ((waddr! (AddrU.f_deflate + 0xa9c)) : word).

Lemma fin_b : forall regs m1 m Y beg lft G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y + lft < 2 ^ 31 -> 0 <= lft -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xa3c)) : word) m s6u_rom) (mkst R (finb_pc h Y beg lft) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = true ->
        DI m1 M (set_pending Y (ds_pending Y + lft))
        /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xa8c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y + lft - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = false ->
        DI m1 M (set_status (set_gzindex (set_pending Y (ds_pending Y + lft)) 0) NAME_STATE))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6x_3 ()) [] "#@G8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1CQ!s%1g0062g007PS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008_S1Eg00:4S1Ff9f8f7O<g00;JS1G!s],5flush!s[$f;O5g00<[S1H!u/%=5S1If<g00><S1JQ!v9$>_S1KQ11!s%$!u{$LO1S1MO1S1Ng00?=S1Og00?YS1PQ15Q1NO2dO3O2g00@<S1Qf7O1O3Q!t4$Q1If=Q!t&$Q1K!w%'!wN$RO1S1SO1S1TQ1OQ!ss&T!ss&Q1Qf9!sn+Cg00AFS1Uf;O1f8O3g00BfS1Vf>!ur%f6f5O6g00D;S1W!vU:f:!sS'O:g00EPS1Xg00EkS1Yg00FGS1Zf!xH$[Q1Yf=g04UOS1\f>O1O2!uW$HOS1]g00MfS1^Q1\f?O1f=!sA%kS1_!u['!y[&`Q!vj,!s%%!s?&aO1S1bO1S1cO1S1dO2S1eO2Q1YQ1Zf>O2S1fQ1X!s6%g00JiS1gg00LHS1hfA!sk%iO2Q1]Q1iQ1_Q!t:&!za$jO2S1kO2O2f5Q1VfDf?f>f=f<f;O6!s}$]Q1Zf@O2!t2'^f@!wf-!w\$l!t3%mO2Q1k!sP&!wQ&NCS1n!sX&!|1$oO2Q1ZO3Q!vo$NcS1pg00OkS1qfEf@g00Q=S1rQ!s%'g00Q\S1s!t1%tO1S1uO1S1vQ1ng00R;S1wf<O1!uO-!}7$xO2S1yO2O5!t]$XQ!x#$SVQ1eO1S1zQ!s]%!v6&!si&eO2!u5&pQ1qfE!ud&!u&$!ta,Q1vO1S1{O1S1|O1S1}O1S1~g00T3S20!s}$!tD,Q1ZQ!s;&!t:$!s2%!vG$!t:7TO2Q!uS'UNS21!sT%!u@,!sT0K!#4<,!yI+22O1S23O1S24O1S25O2Q1~f?!tc1f?!t^$f?!tY<x!tY$g00VgS26!uM76!uM-6!tw,2!tw8lO1S27!tZ%>!sp,fQ1]f>!tS<!uX/aO1S2!#65$29O1S2:!st%=!st,[Q1]f=!st&S2;!sw>1!#7%%!sv%<!w>-XGS2=!w>3!uk%zQ!s@%!uk&=!yN1g00YbS2>g00[5S2?f<O1f?g00\QS2@!vB+!~G2!s%8cO1S2A!tn'!s$/S2BO1S2CO2fEO4!tD%\oS2Dg00^BS2E!tD$>fEO3Q!s;$_]S2F!s;$=fEO3O2!s$Gg00a;S2GQ1>Q1>Q2GQ1B!s%$Xg00aUS2HQ1qg00b^S2Ip,2fxfIQ1JQ1<!wz12!uG'!s2+!s//b!uM/J!ub7KQ1OO3S2LfGg00ceS2MO5Q!tA'1g04W0S2Nf?fFfEfDO4f0Q2MO5O3!wy$!#;#91O5S2O!sH$Hg00fQS2Pg00g1S2Qg00gOS2Rg00gmS2SQ2=f?O1Q1ZO2O1g00hJS2T!yf$Q1\fFO1fD!vR%S2Ug00hgS2V!tM&!#=9FQ1EQ1FfIf1g00iGS2WfG!t&&GO1fEO2S2XO2S2YO<!u$%!#;t%2!#;t,3O1!vG&ZO2!wN:!wW-!w2'S2[!w51\!sl&]O3S2^!t=<R!t=+_O2S2`Q1QQ1gQ1hfG!sr&3!sb<1!#=l$2a!sj+bO2S2c!sj$^g00jiS2dp,1pO1fFO2!#>a0!sp-!#59$e!sk&fO2S2gQ1Qg00l<S2hQ2X!se'!{;'!#BD$!th&2PQ!wv$lYS2iO3!wsU4XLS2jg00m9S2kQ2Y!y9$g04YmS2lO2O<!t>'6Q15O1S2m!tF%g00ogS2nf0g0114S2oQ2mQ2ZQ!s/&_!s/'b!s/'f!s/&!vd/!#85$p!vd&!sG1N!v3&qg011TS2rQ2mO1O3S2sO3!s$'S2tO2Q2iO3S2u!w$,3f1O2S2vQ1IfKf1O2O3!u>%i201rpB1120!vo'i211MpB0121O2i221R!s3$2O2f0!#>y%BO!#>y,CQ!#>d4Q1nfCQ!#>W-!#7X%HfC!#79$Q1w!}8%!#744!s@%O!#=\&?!#=\5H!tG&!t/$~Q20!sX$!#=73?!#=7,?!#=75!sm'!#=7'Q21!td3!sO/!#<e&B!#<e1!v-$]fB!#:B'w!t25!#<h$Q26!ty76!ty-6!tP,!ty5!#<[&A!tP2A!tP%A!tP+x!sa5!#<H%@!sa2@O2S2yQ1]f@!v?;!#<8+!#67'!#<37!u;,=!w}22>Q2?f?O1fBQ!#;|$?O1Q2CO2fHO4!sH$DQ2E!sH$AfHO3!s6$F!s6$@fH!#;$J!t\'^fD!zT:D!zT7IfD!zT,@!zT<@!zT-@!zT6I!tG&!zT,@!zT7@!zT-@!zT6!sm'!zT0@!zT6!sO&!zT'C!xG2C!t4$fC!t/<!zQ,!tv66!tv-6!tM,!sm5!zQ'!{{&!{b/!sH'!z8&!zs&!zZ/!sH'!yw0@!yw<!ta,=!wH2!yw%@O1fC!yw&@!yw'I!yw/@O1fBfI!yw+@!z/$I!ywIQ!#Ar6Q2HQ1q!#@M'MQ2LfKQ!#@a0Q2NfCfJfIfH!#@\1!#@@&Q2PQ2QQ2RQ!#@+$CO!#@+&Q2T!vE$Q1\fJO1fH!tZ%S2zQ!#?zVMf1Q2WfK!sx&KO1fIO2S2{O2S2|!#?u$!#>d-!#>G-K!#>G4!#=z&Q!#=u'J!#=u/2gQ1QQ2hQ2{!s@'!vl'!#=P3zQ!#=KS!uD$jQ2kQ2|!vN$Q!#=</2mQ!#;M'!#;D$O!#;D-!#;?0!#;:&!#;5-YQ1^fF!#3R9G!#3R6LfG!#3R+C!#3R;C!#3R,C!#3R5LQ1^!t/+~Q20!sX$!#3R3C!#3R,C!#3R5!sm'!#3R/C!#3R5!sO&!#3R&F!#3R1F!t4$fF!#9V'}!t25!#3U+!ty66!ty-6!tP,!ty5!#3U&E!tP2E!tP%E!tP+~!sa5!#3n%D!sa2D!sa%D!v<;!#4+0C!#4+;!u8,=!wz2!#4+$CO1fF!#4+%C!#4+&L!#4+-CO1fEfL!#4+'CO1fDfL!#4+I1!z:-H!z:7MfH!z:,D!z:<D!z:-D!z:6MQ1^!t/+!z:$D!z:7D!z:-D!z:6!sm'!z:0D!z:6!sO&!z:'G!x,2G!x,%G!t/<!z7,!tv66!tv-6!tM,!sm5!z7'!{a&!{H/!sH'!yv&!zY&!z@/!sH'!y`0D!y`<!ta,=!wH2!y`%DO1fG!y`&D!y`'M!y`/DO1fFfM!y`+D!yp$M!y`G!#:dFQQ2LfO!#:d5GfNfMfL!#:dIG!#:d/M!#9j%NO1fL!tZ%S30!#:dWQ!#:d$O!sx&OO1fMO2S31O2S32!#:d@O!#:dFN!#:d83!s@+!vl'!#:d230!#:dTQ!#:d'32!#:dGS!#:dP!#3;&J!#3;6PfK!#3;+G!#3;;G!#3;,G!#3;5PQ1^fK!#3;-G!#3;6G!#3;,G!#3;5!sm'!#3;/G!#3;5!sO&!#3;&J!#3;1J!t4$fJ!#8}&33!t25!#3>+!ty66!ty-6!tP,!ty5!#3>&I!tP2I!tP%I!tP+4!sa5!#3W%H!sa2HO2S35Q1]fH!v?;!#3p0G!#3p;!u;,=!w}2!#3p$GO1fJ!#3p%G!#3p&P!#3p-GO1fIfP!#3p'GO1fHfP!#3pG!u++QfL!y{,H!y{<H!y{-H!y{6QQ1^fL!y{/H!y{7H!y{-H!y{6!sm'!y{0H!y{6!sO&!y{'K!wn2K!xQ%K!t/<!yx,!tv66!tv-6!tM,!sm5!yx'!{J&!{1/!sH'!y_&!zB&!z%/!sH'!yF0H!yF<!ta,=!wH2!yF%HO1fK!yF&H!yF'Q!yF/HO1fJfQ!yF+H!yV$Q!yFE!#:6FUQ2LfS!#:65KfRfQfP!#:6IK!#:6/Q!#9<%RO1fP!tZ%S36!#:6WU!#:6$S!sx&SO1fQO2S37O2S38!#:6@S!#:6FR!#:697!s@'!vl'!#:636!#:6TU!#:6+8!#:6GW!#:6P!z_$SfN!~y,J!~y<K!~y-K!~y6TQ1^fO!~y/K!~y7K!~y-K!~y6!sm'!~y0K!~y6!sO&!~y'N!~y2N!t4$fN!#8L'9!t25!~|,!ty66!ty-6!tP,!ty5!~|'M!tP2M!tP%M!tP+:!sa5!#3=%L!sa2L!sa%L!v<;!#3S0K!#3S;!u8,=!wz2!#3S$KO1fN!#3S%K!#3S&T!#3S-KO1fMfT!#3S'KO1fLfT!#3SE1!yU1L!yU-L!yU6UQ1^fP!yU/L!yU7L!yU-L!yU6!sm'!yU0L!yU6!sO&!yU'O!wH2O!wH%O!t/<!yR,!tv66!tv-6!tM,!sm5!yR'!z|&!zc/!sH'!y9&!yt&!y[/!sH'!x{0L!x{<!ta,=!wH2!x{%LO1fO!x{&L!x{'U!x{/LO1fNfU!x{+L!y3$U!x{C!#9NFYQ2LfW!#9N5OfVfUfT!#9NIO!#9N/U!#8T%VO1fT!tZ%S3;!#9NWY!#9N$W!sx&WO1fUO2S3<O2S3=!#9N@W!#9NFV!#9N9<!s@'!vl'!#9N3;!#9NTY!#9N+=!#9NG[!#9NP!~V-N!~V-N!~V6XQ1^fS!~V/O!~V7O!~V-O!~V6!sm'!~V0O!~V6!sO&!~V'R!~V2R!t4$fR!#7['>!t25!~Y,!ty66!ty-6!tP,!ty5!~Y'Q!tP2Q!tP%Q!tP+?!sa5!~r&P!sa2P!sa%P!v<;!#300O!#30;!u8,!sL&!#301OO1fR!#30%O!#30&X!#30-OO1fQfX!#30'OO1fPfX!#30C!u$+YQ1^fT!y,/P!y,7P!y,-P!y,6!sm'!y,0P!y,6!sO&!y,'S!vx2S!vx%S!t/<!y&,!tv66!tv-6!tM,!sm5!y&'!zT&!z;/!sH'!xi&!yL&!y3/!sH'!xS0P!xS<!ta,!sL&!xS2PO1fS!xS&P!xS'Y!xS/PO1fRfY!xS+P!xc$Y!xSA!#8[F]Q2Lf[!#8[5SfZfYfX!#8[IS!#8[/Y!#7a%ZO1fX!tZ%S3@!#8[W]!#8[$[!sx&[O1fYO2S3AO2S3B!#8[@[!#8[FZ!#8[9A!s@'!vl'!#8[3@!#8[T]!#8[+B!#8[G_!#K'U[Q1^fV!~-/R!~-7S!~--S!~-6\Q1^fW!~-2S!~-6!sO&!~-'V!~-2V!~-%V!#6c'C!t25!~1,S!~17!ty,6!tP,!ty5!~1'U!tP2U!tP%U!tP+D!sa5!~J&T!sa2!us$]fT!v<;!~`1S!~`<!u8,!sL&!~`2SO1fV!~`&S!~`'\!~`/SO1fUf\!~`+SO1fTf\!~`B!vg00fT!xb-T!xb6]Q1^fX!xb2T!xb6!sO&!xb'W!vU2W!vU%W!t/<!x_,T!x_7!tv,6!tM,!sm5!x_'!z1&!yp/!sH'!xF&!y%&!xh/!sH'!x00T!x0<!ta,!sL&!x02TO1fW!x0&T!x0']!x0/TO1fVf]!x0+T!x@$]!x0?!#7hFaQ2Lf_!#7h5Wf^f]f\!#7hIW!#7h/]!#6n%^O1f\!tZ%S3E!#7hWa!#7h$_!sx&_O1f]O2S3FO2S3G!#7h@_!#7hF^!#7h9F!s@'!vl'!#7h3E!#7hTa!#7h+G!#7hGc!#IEV!}c$V!}c-V!}c6`Q1^f[!}c2W!}c6!sO&!}c'Z!}c2Z!}c%Z!#5u'H!t25!}f,W!}f7W!}f-W!}f6!tP'!}f&Y!tP2Y!tP%Y!tP+I!sa5!~#&X!sa2X!sa%X!v<;!~=1W!~=<!u8,!sL&!~=2WO1fZ!~=&W!~='`!~=/WO1fYf`!~=+WO1fXf`!~=@!t|+aQ1^f\!x:2X!x:6!sO&!x:'[!v,2[!v,%[!v,4!t/'!x7,X!x77X!x7-X!x76!tM'!x7&!ya&!yH/!sH'!wv&!xY&!x@/!sH'!w`0X!w`<!ta,!sL&!w`2XO1f[!w`&X!w`'a!w`/XO1fZfa!w`+X!wp$a!w`=!#6uFeQ2Lfc!#6u5[fbfaf`!#6uI[!#6u/a!#5{%bO1f`!tZ%S3J!#6uWe!#6u$c!sx&cO1faO2S3KO2S3L!#6u@c!#6uFb!#6u9K!s@'!vl'!#6u3J!#6uTe!#6u+L!#6uGg!#G_UcQ1^f^!};2Z!};6dQ1^f_!};+^!};2^!};%^!#4}'M!sa4!}>-[!}>7[!}>-[!}>6!tP'!}>&]!tP2]!tP%]!tP+N!sa5!}W&\!sa2\!sa%\!#3H3!s^'!}m0[!}m<!u8,!sL&!}m2[O1f^!}m&[!}m'd!}m/[O1f]fd!}m+[O1f\fd!}m>!tz+eQ1^f`!wg+_!uZ2_!uZ%_!uZ4!s^&!wd-\!wd7\!wd-\!wd6!tM'!wd&!y6&!xu/!sH':!x-0!wm/!sH'!w50\!w5<!ta,!sL&!w52\O1f_!w5&\!w5'e!w5/\O1f^fe!w5+\!wE$e!w5;!#5zFiQ2Lfg!#5z5_fffefd!#5zI_!#5z/e!#5$%fO1fd!tZ%S3O!#5zWi!#5z$g!sx&gO1feO2S3PO2S3Q!#5z@g!#5zFf!#5z9P!s@'!vl'!#5z3O!#5zTi!#5z+Q!#5zGk!#5zUgQ1^fb!|h+a!|h2b!|h%b!#4#'R!{8,hQ1^fc!|k/_!|k7_!|k-_!|k6!sm&!|k'!tP3a!tP%a!tP+S!sa5!}+&`!sa2`!sa%`!~u4!s^'!}B0_!}B<!u8,!sL&!}B2_O1fb!}B&_!}B'h!}B/_O1fafh!}B+_O1f`fh!}B<!u</c!u<%c!u<4iQ1^fd!wF/`!wF7`!wF-`!wF6!sm&!wF'b!#4i%R!sH5:!wh0!wO/!sH'!vo0`!vo<!ta,!sL&!vo2`O1fc!vo&`!vo'i!vo/`O1fbfi!vo+`!w#$i!vo9!#51FmQ2Lfk!#515cfjfifh!#51Ic!#51/i!#47%jO1fh!tZ%S3T!#51Wm!#51$k!sx&kO1fiO2S3UO2S3V!#51@k!#51Fj!#519U!s@'!vl'!#513T!#51Tm!#51+V!#51Go!#S|Wfe!|J%e!#3C'W!zr,lQ1^fg!|M/c!|M7c!|M-c!|M6!sm&!|M'e!|'&!t75!|M'd!#4T1d!tr%d!~>4!s^'!|c0c!|c<!tw,!sL&!|c2cO1ff!|c&c!|c'l!|c/cO1fefl!|c+cO1fdfl!|c:!tv+mQ1^fh!vg/d!vg7d!vg-d!vg6!sm&!vg'f!vE2f!vE%f!vE4!s^':!wG<!sH'!vg0d!vg<!tw,!sL&!vg2dO1fg!vg&d!vg'm!vg/dO1fffm!vg+d!vw$m!vg7!#4JFqQ2Lfo!#4J5gfnfmfl!#4JIg!#4J/m!#3P%nO1fl!tZ%S3X!#4JWq!#4J$o!sx&oO1fmO2S3YO2S3Z!#4J@o!#4JFn!#4J9Y!s@'!vl'!#4J3X!#4JTq!#4J+Z!#4JGs!#BUUoQ1^fj!|B/f!|B7g!|B-g!|B6pQ1^fk!|B+i!|B2!%;,$fi!#5U'[!sa5!|E&h!sa2h!sa%h!|}4!s^'!|[0g!|[<!u8,!sL&!|[2gO1fj!|[&g!|['p!|[/gO1fifp!|[+gO1fhfp!|[8!v]2h!v]-h!v]6qQ1^fl!v]+j!uz2j!uz%j!uz4!s^':!w=0!v|/!sH'!vD0h!vD<!tw,!sL&!vD2hO1fk!vD&h!vD'q!vD/hO1fjfq!vD+h!vT$q!vD5!#3wFuQ2Lfs!#3w5kfrfqfp!#3wIk!#3w/q!~}&rO1fp!tZ%S3\!#3wWu!#3w$s!sx&sO1fqO2S3]O2S3^!#3w@s!#3wFr!#3w9]!s@'!vl'!#3w3\!#3wTu!#3w+^!#3wGw!#nAY6fj!{w-j!{w6tQ1^fo!{w+m!{w2m!{w%m!#3V'_!sa5!{z&l!sa2l!sa%l!|Z4!s^'!|80k!|8<k!|8-k!|86kO1fn!|8&k!|8't!|8/kO1fmft!|8+kO1flft!|86!tr+uQ1^fp!v5+n!uR2n!uR%n!uR4!s^':!vm0!vT/!sH'!ut0l!ut<l!ut-l!ut6lO1fo!ut&l!ut'u!ut/lO1fnfu!ut+l!v+$u!ut3!#3+FyQ2Lfw!#3+5ofvfuft!#3+Io!#3+/u!~2&vO1ft!tZ%S3`!#3+Wy!#3+$w!sx&wO1fuO2S3aO2S3b!#3+@w!#3+Fv!#3+9a!s@'O!#3+:`!#3+Ty!#3++b!#3+G{!#?}UwQ1^fr!{O+p!{O2q!{O%q!~^+c!{0,xQ1^fs!{R+!sa3p!sa%p!|24!s^'!{h0o!{h<o!{h-o!{h6oO1fr!{h&o!{h'x!{h/oO1fqfx!{h+oO1fpfx!{h4!u4/r!u4%r!u44yQ1^ft!ul+q!~@&c!sH5!uV0p!uV<p!uV-p!uV6pO1fs!uV&p!uV'y!uV/pO1frfy!uV+p!uf$y!uV1!~>G}Q2Lf{!~>6sfzfyfx!~>Js!~>0y!}D&zO1fx!tZ%S3d!~>X}!~>%{!sx&{O1fyO2S3eO2S3f!~>A{!~>Gz!~>:e!s@'O!~>;d!~>U}!~>,f!~>Gp+01@!#XdXt!{4%t!}}+g!zm,|Q1^fw!{7+t!{7&!sH6!{70s!{7<s!{7-s!{76sO1fv!{7&s!{7'|!{7/sO1fuf|!{7+sO1ftf|!{72!tn+}Q1^fx!u8+u!#471u!us%u!~%4!s^'!uN0t!uN<t!uN-t!uN6tO1fw!uN&t!uN'}!uN/tO1fvf}!uN+t!u^$}!uN/!}]Fp+01BQ2L!x~$!}c6wf~f}f|!}cJw!}c0}!|i&~O1f|!t`%S3h!}cW!tt$!}f$!tv%!s~$!s1$O1f}O2S3iO2S3j!}l@!sV&!}oE~!}o:i!s@'O!}o;h!}oT!uP+!}r%j!}rKD!#=5T!vY'fz!{D+w!{D2x!{D%x!{D3p+01AQ1^f{!{G2w!{G<w!{G-w!{G6wO1fz!{G&w!{G&!t5$!{J/wO1fy!s<%!{M'wO1!zt%A!{P0!u</y!u<%y!u<7BQ1^f|!u<2x!u<<x!u<-x!u<6xO1f{!u<&x!u<-B!u</xO1fz!s<%!u<'x!uO'B!u<,!}dJF!}d&D!}d6{p+01C!s~$!vj&!}mH{!}m/!vD'!|p&CO1!sq%!}v&k!}v[F!}v+D!t+,D!t+%BO2S3lO2S3m!}yDD!}yF!u/%!}|9l!sC-O!~#;k!~#XF!~#,m!~#KH!#<sX{!{J%{!{J7EQ1^p!#7v$!{M0{!{M<{!{M-{!{M6{O1f~!{M&{!{M-E!{M/{O1f}!s<%!{M'{O1f|!s9&O!}a/!ty'F!ty&A!ty2|!ty<|!ty-|!ty6|!xl%@!t|&|!t|-F!t|/|O1f~!s<%!t|'|!u7'F!t|'!}IJJ!}I&H!}I5!tZ$p+01G!t#$!vS&!}LG!s`$!}O3F!|I,G!u_%E!}O'n!}O[J!}O+H!t+,H!t+%FO2S3oO2S3p!}ODH!}OJG!}O:o!sC-!}O<n!}OXJ!}O,p!}OKL!#<PXH!{8&!%`I2~!{8;!xV&!{;'!xe+!{>1!s=&!t$&@Q26!sO'!{D'!%Yb-!sT-B!sB%!{J&!s?-A!s?&O!#</2!tc'A!tc1A!tc9A!st%D!tc,A!tc-J!tc2!sT&C!sB%!tc-A!t|-J!tc%!}3JN!}3&L!}39Dp+01K!s}$p!vD%!}3KD!}33J!|,,K!t}%I!}3'q!}3[N!}3+L!t+,L!t+%JO2S3rO2S3s!}3DL!}3JK!}3:r!sC-!}3<q!}3XN!}3,s!}3KP!$zTX!x#%C!zw1C!zw9!#?a%G!zw,D!zw-M!zw2!sT&!uG$M!zw/!s?&E!s?&O2O2f}Q!&4y;p+0!#>6%p!#8c1!%+M$!&9L$124S3tg012KS3u!s<%O2S3vg012kS3w!s9%f1f0O4g013KS3xO3S3yg014aS3zg0161!tR:O5S3{!#4U%Mf2O2f1!w1'i231w!w6$3i241o!s1$4Q1Xg017HS3|!wo$!}u$IQ1ZO3O1Q3zQ3{p!#;M$!vi'!%FN&!s~'!sh&aS3}Q!wW%HQ1?Q!s4&O1S3~!w/&GO1g018AS40!sE'f0O2S41O3!t9/1^g018cS42g019Cf!{e$!%}S&O2S43!uJ,51l!u?$5Q!tM-3~!x0&GO1Q!t+1IQ!sd,!s_%!#4>MS!#4>%Q!#4>8!{E%p+01Op+01N!#4>LI!#4>2O!#38+P!zD%N!#4>%44!#4>ZS!#4>'Q!t+,Q!t+%OO2S45O2S46!#4>CQ!#4>IP!#4>845!sC-!#4>:44!#4>WS!#4>'46!#4>JU!#4>PCQ1CQ3y!yh%!|x&O!|x1!|s%!|n+Q!|i/L!|i4M!|i,J!|i5!{=3E!sN'!{=1M!{=4!{v8!s_5L!{v8g01:V!w@F!w:$p+01Rp!ym&p!#=M$<O2S47!#AY'!tJ'1yO2S48p+01Ig01;l!s~>!|a$M!tr$p!#=~'Q2!&0|$7O1S49Q47p+01Cg01=CS4:!ub$vQ!#6B&Q1ZQ49O4!s7,2<!s7$S4;O3g01=]S4<!s[4oQ1oO4Q4;O3S4=Q!sH6T!s}%!sH%>!sH625!sj/?!sj7x!sj/@!sj77!sj/A!sH7:!sH/B!sH,4;!s:&Cg01>7S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2Q4:Q4=Q4J!s/$>Q4I!s/$?Q4H!s/$@Q4G!s/$AQ4F!s/$BQ4Eg01>TQ4CQ4Dg01>nS4K!tM%O2!&/c+!s$%Q3t!th&3xO3eg01?HS4LQ1!$Y:$S4MQ1]Q1ZQ1`O2S4N!#Rj$!$4u%!s?%!yR$O!zi+000S4P!sN'!s\$Qg01@0S4Rg01@LS4S!t,%!}P%0000i262Ha!~,$6S4TQ4QQ4R!si'!t-$U!{q-6S4VQ!tr&dO2S4WQ!tg,d!tg,e!#4n&!td'X!t#&!tO&d!tO,!tI'Y!tI1!sh/!sF$Z!tF'jO2S4[!tF-j!tF,kO2S4\!tI1]!tI1j!tI5^!tI1!sk$_!tL1`g01A0S4ap+01!%7V$S4b!sX%!s9$O!&M+%!sA&c!s4'np+01!%,#$!v23dQ4a!~h&Q!~h+e!s_&!s>+O2Q4U!st+!s>&!%'O+!sy1f!{k$rg01AaS4gO1Q3}Q4gO1g01BMS4hQ1Cf1O2S4ig01BkS4jQ1C!sE$CIS4kg01CmS4l!s;'DXS4mg01E7S4nQ4ng01EWS4og01F7S4p!#CF$FbS4q!s1%GES4r!}C$3O2S4sg01GhS4t!#3q$O2O3S4ug01HKS4vQ4uO4g01I2S4wO7g01IRQ!tK&Q4!vf$xg01J4f0f2Q4KQ2PQ2VO2S4y!#;[$g01Jff0f2O2Q2VO3dg01KR!tM$Zf1O3O4S4zi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y3$:!sr$!%iM$^f0!#7l%{Q4{O!#:l$:f0p+01WO1i2;7__arith!so$;i2<7__sat22!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$CO@Q4MQ4PQ4TQ4VQ4WQ4XQ4YQ4ZQ4[Q4]Q4^Q4`Q4bQ4dQ4eQ!y['Q!yV/Q4iQ!yB,L1S4|!wp,mQ!y3$Q4oQ4k!s=9pQ1CQ!xu%1ZO2S4}g01LUS4~Q4sO4Q4wO7S50g01M<S51Q4nO1!ssB}g01M^S52!y]$!sh$O8Q4xQ4z!xY%!xM%!xD%!x<%S53!tP$]Q1Zf0O2S54!|h'^f1!xL%55!#4$/:S56!xR&p+01DO!x;%;!xA%!x6%!x'%!wx%!wm%!wb%!wW%!wL%!wJ1!w>/!wV/!wJKQ!wEXq!s+$s!wN'mO2O3Q52g01NES57!wi-`O2S58Q1<O3S59!wf+:Q!waI!t7%u!st&49O2S5;!t:$Q!st+!wrC!tV$Y!},%!&/='S5<!s;%Q55!s~$!s<$!wu/!wr-@!wr\!t1%47Q42!&Yg$5=!t9&ef:OB!#^>+RQ!#CY$48O5g01NhS5>!#7I%!%]D$!xe0!x>2g01OOS5?!ve&!xH'!{[AQ4~Q!wq%58Q10Q1:O1O3S5@!wk+A!vv;Q4Of0!v0%i2D6__sat!s6%Di2E!s6%1!s6$E!#L8%!#9k0!%_f&S5!&Dv$Q5B!#9{%!sJ,!%Z5&!t{$KQ1Cf0O2!#6@$f0!sM,M!#:^&3g01Om!#Fe%3HWF!#`'%Y!#R;&g01QBS5C!sI$!#X9&!s5+!&_`,9O1S5DO2S5EO2S5FO2g01Rg!#I%B!&TH'ra!#H6$,2H!#MO$p!#I;'p!#Q{/HO@Q1XQ4!zH&!sR$!&RN0LO1S5GO1S5HO1O1S5IO2S5Jp,1S!#>e%^p,1Sg01TAO2S5K!sj$!#ZR&!t#%5Jg00n[S5L!#PM$!s_'Q!s7'g01UKO2S5M!sd-!vU%!tN$Ng01VYS5O!vL-!}@%PO2S5Q!u70TQ!tr%R!#Qe'!t>+!s7'Q!s^%!v5$T!#?`+!u+2R!u[,!uM%T!sG3Q!uH1!u5%!sL%!tc2U!tc$!t`2!tO%U!tO/!#WQI]!#WQ%[!#WQ8!s~$Zp+01Yp+01X!#WQLS!#WQ2Y!#VK+Z!#UO$!%NG&5T!#WQZ]!#WQ'[!t+,[!t+%YO2S5UO2S5V!#WQC[!#WQI!%NY95U!sC-O!#WQ95T!#WQW!%N_+5V!#WQJ!%NbP!yt/V!yt$!zm3V!zm1!sQ%W!zG%!zw7W!zw7X!|\&W!zz8X!zz0!|$,W!t/8X!t/7Y!|$=Y!wW-!{~Ia!{~&_!{~9!z2$!tD$]p+01\!{~MW!{~3]!zx,^!y|%!%F]&5X!{~[a!{~+_!t+,_!t+%]O2S5!|'$Z!{~D_!{~J!%Fo95Y!sC-!{~<X!{~X!%Fu+5Z!{~Kc!{~\Z!{S=Z!zJ7\!zJ=\!u{,p!|U$!uoSp+01`!wd%<!#js$W6S5[Q1q!&lW6!&h;6!s/%2p!#<v$\!xS&!s3$]O1S5^!s8,!s<%_!&mY8!sO5`!tQ:1Q5]!sR1O1S5ag01X=!uh=O6S5b!v51Q5P!u{,O;!uv%YLS5c!vcPb!sk$g01Z[S5d!ss%1g01\;S5e!s5,]YS5f!s5&!{y&`O1O?!{u'Cg01_7S5g!sJ'5g!#Bq&3!sJ/`WS5!sd'Q5h!sJ-HQ1CQ5C!sB+!#CY'!$,UPf!#4]%d!#4]8!~^$c!uo,!#4]L\!#4]2b!#3W+c!~[%a!#4]&i!#4]Zf!#4]'d!t+,d!t+%bO2S5jO2S5k!#4]Cd!yq&!#4]Bc!#4]9j!sC-!#4];i!#4]Wf!#4]+k!#4]Jh!#4]O!~`%5_Q5`Q5aQ!|G:!xs%!|G$Q!|BR!{~$dQ!|=%cO1Q!|8%!s0$f!s0'!wO%c!|30Q!|-%c!|-:Q5!sZ'!|%<c!|%8!u9U!tu$e!u9&d!u9+d!u9+d!u9+d!u97d!u9Ad!u9>d!u95!~:Jj!~:&h!~:9`p+01g!uT,!~:M`!~:3f!}4,g!|8%e!~:'l!~:[j!~:+h!t+,h!t+%fO2S5mO2S5n!~:Dh!~:Jg!~::m!sC-!~:<l!~:Xj!~:,n!~:Kl!~:Q!{MQ!vO$g!{M&f!{M+f!{M+f!{M+f!{M7g!{MAg!{M>g!{M6!t+2h!t+Ah!t+>h!t+3!|QJn!|Q&l!|Q9!vF$kp+01jp+01i!|QMd!|Q3j!{K,k!zO%i!|Q'o!|Q[n!|Q+l!t+,l!t+%jO2S5pO2S5q!|QDl!|QJk!|Q:p!sC-!|Q<o!|QXn!|Q,q!|QJ20!$&oP!z@-j!z@Ak!z@>k!z@4!sc2l!sc>l!sc1!z{I22!z{%20!z{9!tD$o!vc$p+01m!z{Mh!z{3n!yu,o!xy%m!z{'r!z{Z22!z{'20!t++20!t+%nO2S5sO2S5t!z{C20!z{Jo!z{:s!sC-!z{<r!z{W!uY%!z{%t!z{K4!z{W!xY$n!yw>o!yw1g01b:!#DDE21!|^%=!#P_&cES5u!s_/!sK%!v#'!wU$8!sQ%dVS5v!#lg$!sH&!sD$!$>/%efS5w!x,&!s8%gCS5x!sV-p!sV0hRS5y!tt,+02!x`%g01i_S5z!t4+g01jiS5{!x~%!s?&!#em/3Q1=!$5i&A!sv%f0O1Q51Q1@O1S5|O3O1S5}!sK,+023f1O1Q!sB%!wc%i2F1x!wh$F!wh'!s$%!tG$!vD42!vD/1!vD$Q!v?+2!v?'1!$DJ$!v:%1!v:$Q!v5+2!se,!sL%!v012!uj/!sx$Q!u~12!u~5!u\24!u\4!uW5!#4LI7!#4L%5!#4L8!u$$4!vx$!u2%!#4LKm!#4L123!#3F+4!~J$2!tx&S5~!#4LZ7!#4L'5!t+,5!t+%3O2S60O2S61!#4LC5!#4LH24!#4L860!sC-O!#4L:~!#4LW7!#4L'61!#4LJ9!#EtP!{k44!{k/3!{k25!{k'4!{k/4!{k25!se'4!{k85!{W/5!{k65!{kD7!{kG!u//6!u/'5!u//5!u/26!u/'5!u/86!ts/6!u/66!u/D8!u/D!}rJ;!}r&9!}r8!#8d$8!vI$!u0%!}rK!#5$$!}r/7!|l,8!{p%6!tx%S62!}r[;!}r+9!t+,9!t+%7O2S6!}w$4!}rD9!}rJ8!}r:3!sC-O!}r:62!}rX;!}r,4!}rK=!}rQ!{C'8!{C'7!{C/8!{C29!{C'8!{C89!{//9!{C69!{CD;!{CE!tl+9!tl2:!tl'9!tl8:!tX/:!tl6:!tlD<!tlB!}/J?!}/&=!}/95!t9$!v+$!u-%!}/L5!}/3;!|%,<!{,%:!}/'5!}/[?!}/+=!t+,=!t+%;O2S66O2S67!}/D=!}/J<!}/:6!sC-!}/<5!}/X?!}/,7!}/KA!}/Q!{$$;!{$2=!{$'<!{$8=!zl/=!{$6=!{$D?!{$C!t]/>!t]'=!t]8>!tI/>!t]6>!t]D@!t]@!|]JC!|]&A!|]99!t7$!us$!u+%!|]L9!|]3?!{W,!$oj$2>!|]'8!|][C!|]+A!t+,!$o3$2?O2S69O2S6:!|]DA!|]J@!|]:9!sC-!|]<8!|]XC!|],:!|]KE!|]Q!zq'@!zq'?!zq8A!z]/A!zq6A!zqDC!zqA!tB5B!t-/B!tB6B!tBDD!tB>!|3JG!|3&E!|39!{V$D!uV$!u&%!|3L=!|33C!{,,!$oA$2B!|3';!|3[G!|3+E!t+,E!t+%CO2S6<O2S6=!|3DE!|3JD!|3:<!sC-!|3<;!|3XG!|3,=!|3KI!|3Q!zV1D!zB/E!zV6E!zVDG!zV?!sn+F!t&6F!t&DH!t&<!{XJK!{X&I!{X9!t3%!u<$!t_$!{XMA!{X3G!zR,!%-t$!~l'S6>!{X[K!{X+I!t+,I!t+%GO2S6?O2S6@!{XDI!{XJH!{X:?!sC-!{X<>!{XXK!{X,@!{XKM!{XQ!z&$H!z>6I!z>DK!z>=!sl+J!slDL!sl:!{&JO!{&&M!{&9E!t1$!t|$!t]$!{&ME!{&3K!y|,!%+k$2J!{&'A!{&[O!{&+M!t+,M!t+%KO2S6BO2S6C!{&DM!{&JL!{&:B!sC-!{&<A!{&XO!{&,C!{&KQ!{&VL!z$DO!z$:fV!#~~Q2Op+02N!#~~$2MO!#~~%!s0%f!s0'!w`,?!#kg$l7S6D!#Bd%Og01m@S6E!u%&!+$`'rQ1sO1g01nNS6FQ1C!t4&NO1O2g01ofS6G!s=2O7Q1XQ!t&/21>S6H!t&'`Q1tQ!ss&e!s\+Q!sn&e!sn?2JS6I!sn7f!sn4f!sn1g023VS6J!ss'!$Cb'!vt&1S!v@&NO1O6!sW%4gS6K!sW'!sN$!sJ-!#oh$266S6L!sG83!sG%7PS6M!x=PP!to%!sp,<g028cS6N!sT$!w1,!vK,!ue,!s]-5!zc'O!#ELLT!#4n%R!#4n8Jp+02Q!ts,!#4nLJ!#4n2P!#3h+!%,C$2O!#4n&O!#4nZT!#4n'R!t+,R!t+%PO2S6!s'$Q!#4nCR!#4nIQ!#4n9P!sC-!#4n;O!#4nWT!#4n+Q!#4nJV!#4nO!}#+QQ!~n;Q!~i/P!}+/!s8,!}t2RQ!~_>Q!~_4Q!si9!~Z=Q!~Z4!si/!~U'R!~U<Q!~U&Q!~P+R!~//Q!~P&Q!~K%!sB4!y@$!~FRS!t`%!sk,<Q!~A1Q!~A+Q!~A+Q!~A+Q!~A4!vK/S!w6?R!w64R!w66S!w6?R!w64R!w66S!w6<R!w64S!vr/R!w61!sB4!w6WT!t`%!sk,!w63R!w6+R!w6+R!w6+R!w61!#6OIX!#6O%V!#6O8!s'$U!tl,!#6OLN!#6O2T!#5I+U!#4M$S!tx%S6R!#6OZX!#6O'V!t+,V!t+%TO2S6SO2S6T!#6OCV!#6OIU!#6O9S!sC-O!#6O:R!#6OWX!#6O+T!#6OJZ!#6OXU!}J?T!}J4T!}J6V!}J?U!}J4U!}J6V!}J<U!}J4V!}-/U!}J1!sB4!}JW!yr'!sk+!}J3U!}J+U!}J+U!}J+U!}J2!vI/W!vI?V!vI4V!vI6W!vI<V!vI4W!v,/V!vI1!sB4!vIWX!t`%!sk,!vI3V!vI+V!vI+V!vI+V!vI/!#4kI\!#4k%Z!#4k8Rp+02Y!tj,!#4kLR!#4k2X!#3e+Y!~i%W!#4k&U!#4kZ\!#4k'Z!t+,!$t:$2XO2S6VO2S6W!#4kCZ!#4kIY!#4k9V!sC-!#4k;U!#4kW\!#4k+W!#4kJ^!#4kXY!|]?X!|]4X!|]6Z!|]<Y!|]4Z!|A/Y!|]1!sB4!|]W[!t`%!sk,!|]3Y!|]+Y!|]+Y!|]+Y!|]0!u\/[!u\<Z!u\4[!u@/Z!u\1!sB4!u\W!{Z$[!sk-!u\3Z!u\+Z!u\+Z!u\+Z!u\,!#39I`!#39%^!#398!{r$]!th,!#39LV!#392\!~3,]!}7%[!#39&!$vGZ2`!#39'^!t+,!$wM$2\O2S6YO2S6!$vGC2^!#39I]!#399Y!sC-!#39;!$vGW!uY%!#39$!$vGJ2b!#39P!{p']!{p<\!{p4^!{T/]!{p1!sB4!{pW_!xD&!sk+!{p3]!{p+]!{p+]!{p+]!{p-!u-/_!tj/^!u-1!sB4!u-W`!sp$!sk-!u-3^!u-+^!u-+^!u-+^!u-'!}vJd!}v&b!}v9Zp+02a!tf,!}vMZ!}v3`!|p,a!{t%_!}v'[!}v[d!}v+!$tf+2b!t+%`O2S6!}{$]!}vDb!}vJa!}v:\!sC-!}v<[!}vXd!}v,]!}vKf!}vQ!{B'a!z~/`!{B1b!sB/a!{BZc!wp&!sk+!{B3a!{B+a!{B+a!{B+a!{B+!te+c!te/b!teZ!tI$c!sk-!te3b!te+b!te+b!te+b!te%!}#Jh!}#&f!}#9^p+02e!td,!}#M^!}#3!$|[+2e!z}%c!}#'^!}#[h!}#+!$sS+2f!t+%dO2S6_O2S6`!}#Df!}#Je!}#:_!sC-!}#<^!}#Xh!}#,`!}#Kj!}#Q!xo$e!zy/d!zyZg!wQ&h!xT&!zy4e!zy+e!zy+e!zy+e!zy&!tGU!se$!x</!tG3!$tF'2!$tF'2!$tF'!sX$5!|@Jl!|@&j!|@9bp+02i!tb,!|@Mb!|@3!$za+2i!z>%g!|@'a!|@[l!|@+!$sB+2j!t+%hO2S6bO2S6c!|@Dj!|@Ji!|@:b!sC-!|@<a!|@Xl!|@,c!|@Kn!|@Q!z[Qj!ub$!vW&h!z[$1Xg02:3S6d!vk&Q1X!sz&!s6+Q5yg02;HS6e!t1@!t#&iO1O8p+02k!si%!w`$!#~L$jQ2h!sW'O2S6fQ1EO!#~S6l!$?S@!|a1j!|a+j!|a+j!|a+j!|aM30!|a&n!|a9!t$$m!tn$!uV$!|aMf!|a3!$zq+2m!z_%k!|a'g!|aZ30!|a+!$u$+2n!t+%lO2S6!|f$i!|aDn!|aJm!|a:h!sC-!|a<g!|aW!uY%!|a%i!|aJ32!|aM!sJ%f0Q!{u%l!{u2m!{u'Q!{pIl!{p'n!sd%!{p-mQ!{c=o!$H8B!t`,n!t`Rm!t`'o!sd%!t`-n!t`=30!$@~>!}C1n!}C+n!}C+n!}C+n!}CN4!}C%32!}C9jp+031!tl$!uG$!}CMj!}C23!$}9+31!{A%o!}C'j!}C[4!}C'32!t+,2!t+$30O2S6kO2S6l!}CC32!}CI31!}C:k!sC-!}C<j!}CX4!}C,l!}CK6!}CU!{T+30!{TQ30!{T&32!u{%!{T,31!{T>3!$ITB!tNK1!tN'3!x8%!tN-2!tN>!$zE<!|z132!|z'!s0%f!s0'!yP,!|zK8!|z&6!|z9np+035!tj$!uE$!|zMn!|z34!{t,!$yg$3!zU&S6m!|z[8!|z+6!t+,6!t+%4O2S6nO2S6o!|zD6!|zJ5!|z:n!sC-!|z<m!|zX8!|z,o!|zK:!#;?U!{BL3!{B'!y,%!{B/5!{B>7!$J|D36!sf>!$xS:!|$26!|$+6!|$+6!|$+6!|$N<!|$&:!|$8!#3`$9!th$!uU$!|$L!}_%!|$/8!zz,!$wu$37!|$'p!|$[<!|$+:!t+,:!t+%8O2S6qO2S6r!|$D:!|$J9!|$:q!sC-!|$<p!|$X<!|$,r!|$K>!|$W!zZ$8!zZ>;!zZI9!zZ+9!zZ+9!zZ+9O1O5f0!sZ2:!sZ+:!sZ+:!sZ+:O!'Ja&HQ1C!$?<-3;O1O2Q5OQ1`!%CB,2S6s!x:,C!$0O-!sX'!%Cn6!#{1,!sM'h!sM2g02<XS6tg02=lS6u!tp&;O1O1Q!s5%!sW&1S6v!t'/1^Q42g02?KS6wQ1Cg02?kS6x!sh/O2O1S6yg02ALS6z!sA/S6{O2!sk%Q!sf$Q!sa%!t<'O2S6|O1S6}Q!s_%!s?/~!tW&YQ1ZQ!so%YQ6}Q6y!y,'O!#mQK3A!#38%?!#3887p+03>p+03!~e$<!#38L7!#382!$y~+3>!}6%<!#38%70!#38ZA!#38'!$rS+3?!t+%=O2S71O2S72!#38C?!#38I>!#3887!sC/!#38:70!#38WA!#38'72!#38JC!#Z6O!}>5=!$+H$!}+<>!}+I>!}+9Q6tQ!|z+>!|z%!|k5!{~0!sO'!|a$73Q!|\+!s<$S74O2Q!{~1!s9$!{~%73!{~0!uH8?!uHI?!uHF?!uHK?!uH,5!uH,!s<$S76!uH56!uH,!$EiS3E!~F&C!~F9;p+03Bp+03Ap+03@!~FM;!~F3!${g+3B!|D%@!tx%S77!~F[E!~F+!$tf+3!'#Y$3AO2S78O2S79!~FDC!~FJB!~F:8!sC-O!~F;7!~FXE!~F,9!~FKG!~F]!{\$A!{\IB!{\FB!{\KB!{\,:!{\,!s<$S7;!{\5;!{\,:!}|>f!xM'!twCC!twKC!tw,<!tw,!&hU$7=!tw5=!tw,<!}SRI!}S&G!}S9?p+03!y;%p+03D!}SM?!}S3!$}/+3F!{Q%!,i|&7!$u[Z3I!}S+!$va+3!'#]$3EO2S7?O2S7!$u[C3G!}SJF!}S:?!sC-!}S<!$u[W!uY%!}S%!$u[J3K!}S]!{3$E!{3FF!{3KF!{3,A!{3,!s<$S7B!{35B!{3,A!}&2!tN/G!tNKG!tN,C!tN,!s<$S7D!tN5D!tN,C!|YPM!|Y&K!|Y9Cp+03J!xA$p+03H!|YMC!|Y3!$~0+3J!zW%!,ZV&7E!|Y[M!|Y+!$x8+3!'#'$3IO2S7FO2S7G!|YDK!|YJ!,Zh97F!sC-!|Y<E!|YX!,Zn+7G!|YK!,ZqQ!zb1I!zbKJ!zb,H!zb,!s<$S7I!zb5I!zb,HO!#:41!t/8K!t/,J!t/,!s<$S7K!t/5K!t/,J!{iNQ!{i&O!{i9Gp+03!s0$Mp+03L!{iMG!{i3!$~o+3N!yg%!,O[&7L!{i[Q!{i+!&zV+3O!t+%MO2S7!s'$N!{iDO!{iJ!,Om97M!sC-!{i<L!{iX!,Os+7N!{iK!,OvW!zC7M!zC'!z@,!s9&!z=2!sE+N!sE&!zI%!sx5!sF&!s&$2!sf6O!sfBO!sf,!{HJU!{H&S!{H9Kp+03R!w0$p+03P!{HMK!{H3Q!zB,!$yI$3!,Dm&7!$zOZ3U!{H+S!t+,S!t+%QO2S7PO2S7!$zOC3S!{HJ!,E#97P!sC-!{H<!$zOW3!,E,+7!$zOJ3!,E0Q!yz1Q!yzBR!yz,g02BoS7R!#BN,d!vm'2!s;$!$^<%3U!${R;f0!${B-3!$k{%i2G1z!tr$GfrQ6sfEO6!st,T!$|H=s!su0!tX$O7Q!tr0e!t7+!tr0V!$mu1!th,!sW$!$lz%!tc&o!#OR+fB!tj/!$nc3!sN+!st0T!tg7f!t6+!tg0!$kP2!tg,!sW$V!tg0l!#Ff+f?!tg/!$oa3!sN+!st0!u]&g02CK!zgC!&c>2!zt&,2HH!}%%!#4p%E!sD$!yj$!sN&!&d`&2AO1S7SO2S7TO2S7UO2S7V!sa-Zp,1!sE$W!s5$^p,!&co2!&Lc,!s+%2a!~+&!s$0S7XO2Q!t4%YO2S7Z!t4']!{e$!yg&!{_%1^!yx,6s!s^&O2S7[!ti/!xX+!s[,H!s[7\!s[1I!s[3!w]'!#kt%!#Km'2!sj-]!sj0!#4B&O2S7^Q1YQ5S!uQ&_O2S7`!sS0!&SL+S7a!tB&!s:'!vi&29O1S7bO1S7cO2S7d!st&eO2S7f!st/g02DdS7g!xu$!u;-!s8+Q6~O2S7h!u0+i!sb/F0S7j!sb+S7k!wE$^Q!s;+!{q&6v!ut0lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7s!#;w$7VQ7s!#;BI!&ec%3!&ec83Sp+03Zp+03Yp+03!&ecL3!&ec23!&ec+3!$pO$3!&ec&7t!#;BZ!&ec'3!&ec+3!&ec$3!{G$uO2S7v!#;BC!&ecI3Z!#;B9u!sC-!#;B;t!#;BW!&ec+7v!#;BJ!&ecP!yE%1XQ7ZQ7r!yNJ!&c3%3!&c383!wZ$^!u6$p+03!&c3L3!&c323!&c3+3!$jd$3!&c3&7w!yN[!&c3'3!&c3+3!&c3$3]O2S7xO2S7y!yND!&c3I3!&c397x!sC-!yN<w!yNX!&c3+7y!yNK!&c3P!yE%1XQ7[Q7q!yNJe!yN&c!yN9[p+03b!u6$p+03`!yNM[!yN3a!xH,!$f<$3!+yC&7z!yN[e!yN+c!t+,!&]&$3aO2S7{O2S7|!yNDc!yNJ!+yU97{!sC-!yN<z!yNX!+y[+7|!yNK!+y^P!yE%1XQ7\Q7p!yNJi!yN&g!yN9_p+03f!u6$p+03d!yNM_!yN3e!xH,!$bc$3!+po&7}!yN[i!yN+g!t+,!&X>$3eO2S7~O2S80!yNDg!yNJ!+q%97~!sC-!yN<}!yNX!+q/+80!yNK!+q2P!yE%1XQ7]Q7o!yNJm!yN&k!yN9cp+03j!u6$p+03h!yNMc!yN3i!xH,!$_q$3!+i4&81!yN[m!yN+k!t+,!&U;$3iO2S8!t,$3!yNDk!yNJ!+iF982!sC-!yN;81!yNX!+iL+83!yNK!+iOP!yE%1XQ7`Q7n!yNI41!yN&o!yN9gp+03n!u6$p+03l!yNMg!yN3m!xH,!$\^$3l!yN'!'^NZ41!yN+o!t+,!&Sf$3mO2S85O2S8!'^NC3o!yNJ!+bJ985!sC-!yN<!'^NW!uY%!yN%!'^NJ43!yNQ!yE$1XQ7fQ7m!yNJ5!yN%43!yN9kp+042!u6$p+040!yNMk!yN241!xH+4!$Xi$4!uC&S8!$/?Z45!yN'4!&Lh+43!t+%1O2S88O2S8!$/?C43!yNI42!yN:8!sC-!yN<!$/?W!uY%!yN%!$/?J47!yNQ!yE$1XQ7iQ7l!yNJ9!yN&7!yN9op+046!u6$p+044!yNMo!yN3!&Q++4!$U=$44!yN':!yN[9!yN+!&HD+47!t+%5O2S8;O2S8<!yND7!yNJ6!yN:;!sC-!yN<:!yNX9!yN,<!yNK;!yNQiQ7lg02G;!tgC!#bRD!#al$!sN%O2S8=Q1Y!s6'Q1K!-pL$8>O2S8?O2p+02B!%rPQ4:!v4$!#h2$48!$Mz&!s0%f!s0'!xE%8!&rP&!#e_&4:!%fVG49O1O!%fV/!s8%!%W704:!%Wz=!si1e!si>!%Jx;!si1f!si3J!si+!%?P9!sT$!%?P/4:!sI$!sE-!%5++!sB5!{s$!$zLP4!{o$:!sk-!%&%14!$SO'4!$SO'4!$SO'!sX$!%qqU4!&K'%4!&K'8!#4j$<!tn,!#4tK4!&K'24!&K'+4!&K'$4!&K'&8@!#4tZ!&K''4!$P'+4!&K'$4;O2S8AO2S8B!#4tC!&K'I4!&K'98A!sC-!#4t;@!#4tW!&K'+8B!#4tJ!&K'P!|a+<!~AI;!~A4;!}V6=!~A?<!~A4<!si9!~A=<!~A4<!~A6=!~A<<!~A4=!}}/<!~A1!sB4!~AW>!t`%!sk,!~A3<!~A+<!~A+<!~A+<O!%qq=4>!w6?=!w64=!w66>!w6?=!w64=!w66>!w6<=!w64>!vr/=!w61!sB4!w6W?!t`%!sk,!w63=!w6+=!w6+=!w6+=O!%qqU4!&Pu%4!&Pu849p+04@!tl,!#6OL!&Pu24!$]H+4!&Pu$4!&Pu&8C!#6OZ!&Pu'4!$T4+4!&Pu$4?O2S8DO2S8E!#6OC!&PuI4!&Pu98D!sC-O!#6O:C!#6OW!&Pu+8E!#6OJE!#6OX@!}J??!}J4?!}J6A!}J?@!}J4@!}J6A!}J<@!}J4A!}-/@!}J1!sB4!}JWB!t`%!sk,!}J3@!}J+@!}J+@!}J+@O!%qq;4B!vI?A!vI4A!vI6B!vI<A!vI4B!v,/A!vI1!sB4!vIWC!t`%!sk,!vI3A!vI+A!vI+A!vI+AO!%qqS4!&UU%4!&UU84=p+04D!tj,!#4kL!&UU24!$_m+4!&UU$4!&UU&8F!#4kZ!&UU'4!$WL+4!&UU$4CO2S8GO2S8H!#4kC!&UUI4!&UU98G!sC-!#4k;F!#4kW!&UU+8H!#4kJI!#4kXD!|]?C!|]4C!|]6E!|]<D!|]4E!|A/D!|]1!sB4!|]W!s'$E!sk-!|]3D!|]+D!|]+D!|]+DO!%qq94F!u\<E!u\4F!u@/E!u\1!sB4!u\W!z:$F!sk-!u\3E!u\+E!u\+E!u\+EO!%qqQ4!&Y6%4!&Y684Ap+04H!th,!#39L!&Y624!$aS+4!&Y6$4!&Y6&8I!#39Z!&Y6'4!$Z++4!&Y6$4GO2S8JO2S8K!#39C!&Y6I4!&Y698J!sC-!#39;I!#39W!&Y6+8K!#39J!&Y6P!{p+H!{p<G!{p4I!{T/H!{p1!sB4!{pWJ!xD&!sk+!{p3H!{p+H!{p+H!{p+HO!%qq74J!tj/I!u-1!sB4!u-WK!sp$!sk-!u-3I!u-+I!u-+I!u-+IO!%qqO4!&\&%4!&\&84Ep+04L!tf,!}vM!&\&24!$bp+4!&\&$4!&\&&8!$[3Z4!&\&'4!$\9+4!&\&$4KO2S8MO2S8!$[3C4!&\&I4!&\&98M!sC-!}v<!$[3W4!&\&+8!$[3J4!&\&P!{B+L!z~/K!{B1M!sB/L!{BZN!wp&!sk+!{B3L!{B+L!{B+L!{B+LO!%qq24N!te/M!teZO!sp$!sk-!te3!&]u'4!&]u'4!&]u'!sX$!%qqK4!+_^%4!+_^84!x-$P!td,!}#M!+_^24!$d-+4!+_^$4!+_^&8!$\jZ4!+_^'4!$]p+4!&YA$4OO2S8PO2S8!$\jC4!+_^I4!+_^98P!sC-!}#<!$\jW4!+_^+8!$\jJ4!+_^P!zy%P!zy/O!zyZR!wQ&h!xT&!zy4P!zy+P!zy+P!zy+PO!%qqY4S!tL$!x<-!tG3!&VF'4!&VF'4!&VF'!sX$!%JsI4W!|@&U!|@9Mp+04T!tb,!|@MM!|@3!$d~+4T!z>%R!|@'!&R+Z4W!|@+U!t+,!&S2$4SO2S8!s'$!&R+C4U!|@JT!|@:S!sC-!|@<!&R+W!uY%!|@%!&R+J4Y!|@Q!z[QU!ub$!vW&S!%qq%!%hu$4UO!%hu/!s6&!%TyK4T!%Ty%4V!sd%!wV$5z!xO%!%L];4W!%qZM4!&Q6'4!&Q6'4!&Q6'!xx$!|JK[!|J&Y!|J9Qp+04X!tn$!uI$!|JMQ!|J3W!{D,X!zH%V!|J'!&McZ4[!|J+!$\:+4!&Ni$4WO2S8VO2S8!&McC4Y!|JJX!|J:V!sC-!|J<!&McW!uY%!|J%!&McJ4]!|JM!sJ%!%qZ&4W!{c2X!{cRW!{c'Y!sd%!{c-X!{c>Z!%qZK4Y!t`RX!t`'Z!sd%!t`-Y!t`>[!%qZK4!&NQ'4!&NQ'4!&NQ'!yq$!}CK_!}C&]!}C9Up+04!{I$[!uG$!}CMU!}C3!$dK+4\!{A%Z!}C'!&KmZ4_!}C+!$`/+4!&Ls$4[O2S8YO2S8!&KmC4]!}CJ\!}C:Y!sC-!}C<!&KmW!uY%!}C%!&KmJ4a!}CU!{T,[!{TR[!{T']!u{%!{T-\!{T>^!%qZi4\!tN'^!x8%!tN-]!tN>_!%qZI4!&L}'4!&L}'4!&L}'!yP$!|zKc!|z&a!|z9!y[$`!tj$!uE$!|zMY!|z3!$gw+4`!zx%^!|z'!&JqZ4c!|z+!$c[+4!&Kw$4_O2S8\O2S8!&JqC4a!|zJ`!|z:\!sC-!|z<!&JqW!uY%!|z%!&JqJ4e!#;?U!{BL^!{B'!y,%!{B/`!{B>b!%qZD4a!sf>c!%i~G4!&K['4!&K['4!&K['!xV$!|$Kg!|$&e!|$9]p+04!tA$c!uU$!|$M]!|$3!$jQ+4!+GO$4b!|$'!&IrZ4g!|$+!$f5+4!&Jx$4cO2S8!|,$!&IrC4e!|$Jd!|$:_!sC-!|$<!&IrW!uY%!|$%!&IrJ4i!|$W!zZ$c!zZ>f!zZI!+E{'4!+E{'4!+E{'4dO1O5g02HQS8a!v#C!$LW=Q1|g02IfS8bg02JQS8cQ1|Q1~O!,+s$K!0::$8d!,'O$8eg02JiS8fg02KNS8gQ1CQ8cQ42Q1]g02KmS8hQ1|Q8d!+oW$Q8dO2S8iQ1~Q1o!s:&!sr%jO<!+wz3!+r]Pt!t/,kQ4~!+wU&!t+$l!+r`%!+r];8e!+r]&O4O>Q5z!v_%g02LOS8m!sp$Cg02LlS8nQ3v!vI%MHQ1E!w'%2sp!w01O6S8o!,8k/1ZO4S8pO4S8qO3g02NZS8!,+?$CQ8qO3!y8%1XQ1Y!#rF'g02O7S8sQ1<f0O2S8!,v3$Q8tQ7d!~H%uf4f1f2f!,F]$8vO2i2H2Hx!zM$H!s+$FQ1=Q8u!z90i!z91!sQ$!z9$!yZb}Q8bQ8cQ1}!yP/1aO1S8w!wV&xQ8fQ!yF1Q8h!sb$w!yA'wO2!y>&!y3lwO2Q4~Q!x}Fx!x}8Q!xx'Q!xs&}Q8oQ!xA%yO3Q!x<,y!x<1!%45+!x-/h!x-%zf6f1Q8v!#3G%!wx/z!wx0k!wx:g02Oa!wn3HPO4!%9;$p,1SO2g02Q3!sK=!%75,g02RH!sP87kg02S[!sl9!%:Q%g02TnS8{!ug&!ud&!s5'!,h4%g02V=!smCWPS8|!sm1|!sm4X^!zkSp,2HFO:!+f#'!&O&+!%=U4!+#;&!s$$S8}O2S8~Q8}O2!sT4!s%5;!sc/!sk+90O!%:=&!shD!s%$7b!sn7!s$%Q8~!u~&Z3Q1E!u{/!#4?3p,2HLO8!ye$CQ1np,1!/S:$S91Q1ZO3g02[I!slS!%=I,!sq$2!sq'\b!sqL]!%>z193g02^9!sfQ!%>:,p+04j!0Uz:p+056!&,u+=!#=u$57!0My&o!0My$94O2Q1Q!|J$!#@R/!sU2`!sU&5!sU$!yb,jO2S96O1S97!sd=5!0O6%98!sd%!}:+1S99!#AI'!t@2KQ5GO1S9:!sb&;!tw&!$bx%!#Ad%!#F%H5:!#F%$58!#F%750!tH$!vQ$p+055!#F%K50!#F%15!&@Y+5!$i<$5!$+'%S9<!#F%Y5:!#F%&5!&9c+5!+3`$56O2S9=O2S9>!#F%B5!0af&!#F%A57!#F%89=!sC-!#F%:9<!#F%V!uY%jQ2kQ9>!#F%I5<!#lhO!y{/9Q!{^B:Q!{P$!{;7:Q!{,$!zw4:Q!za;!sg2;!t&=;!t&:;!t&9!{cJ>!{c&<!{c94!t0$!u9$!v:$!{cM4!{c3!&@<+5;!ya%9!{c'?!{c[>!{c+<!t+,!$f7$5:O2S9@O2S9A!{cD<!{cJ;!{c:@!sC-!{c<?!{cX>!{c,A!{cK@!{c\=!z>=>!z>:>!z>:!se2?!se:?!se7!z{J!-;r%5@!z{98!t-$!tr$!uR$!z{M8!z{3>!yu,!&<#$5=!z{'B!z{[!-<2'5!-<2+5!$^c$5>O2S9CO2S9D!z{D@!z{J?!z{:C!sC-!z{<B!z{X!-<;+9D!z{KD!z{\A!yy:B!yy7g02_N!$9I$5Ap,1Sg02`\S9Eg02al!+O&-5!+0W$,1SO6S9FQ1}Q2:Q1~Q1U!wx,3=Q4KQ1?Q!,sh$8gO2S9GO1g02c:S9HQ9GQ9EQ1}!|&$!sQ%1CO1Q9HQ1CQ!s}$!wE$<!,It'5A!%_;&2:O2S9I!tB0O5!%c#%!s8%AO1!s3$!sb'CQ!sV$f0O5!vL$Gf0p!{o'5O6!sO,B!sO%!sC$O5g04[!|J$C!xJ++05Bp+03?O5!t,/!ti'7O2S9J!ti$!{#$B!#Z#%cXp+05D!sm/Cp+03@!sm/D!sm'5DO2S9KQ1~!#G'+5g02e0!sP&!$TT;5!+0g%XO7!s~,EQ!%_/412Q24O1S9L!#E3$MO2S9N!u/$g!sq,!tF&f?!#UV_!$t?%1|!#U^&!s7+O!#Uc'3O1!#ZI$9O!#U`9!s['!sS&!#[q%!,w;'9P!#\F%8i!#Urh!t%-QQ4~Q8k!#UzB9!,OX'O4!ua'|!u/$~O1S9!/xT$Q8dQ5NO2S9S!u_:!u<&Q9RQ5N!u^&5N!{s$!uM`!#^C-!sv$!uECS!#XA,@g02gT!#X4&!'x<&2ha!#^-?9TQ8pO4!s]'|Q!s7&O2g02j:!#9V%!&9h&g02j\S9UQ1!~d$!sC03!#:,+!&:?'2!s:,!-:+&Q2PQ!sg2A!sg+!#<4G!$Ms%5!$Ms$S9V!#<7-PQ1=!#;d$f3!#;T'!$M;+5!$M;$5JO2S9WO2S9XO2S9Y!0}=3!,<-4!1+C0!,<1$!s$;S9Z!#OP%[!1&g;!0~,19!0~,%9]n010!s#$20!#ha$!#>A89Y!#=_Z!$OF'5!$OF+5!$OF$5KO2S9^O2S9_!#=_C!$OFI5!$OF99^!sC-!#;y&S9`!#=b3Y!#=bW!$OI+9_!#=b-S9a!#=e>!$OL5S9b!#=h;1!{00B!{0&S9cg02k?S9d!#Yi%!sF%CO!,[y%9e!s>$H!,[N%!sY$fi2I4hc3!t'%IQ!sb&Z!sP+Q1nf0!,\=%ZO3!#;n$!#6e&ZO2S9g!t6,f0O6p!%My&fO6!si%!s8$!t>&h!#=#$p+03hQ!#<z-M!,FI$5I!,g$$9iQ1v!#=/'Ip+03j!,gW$!#=,,L!sZ&!0_2,ZO5g02k]S9jg02l>S9kg02mLS9l!t7'g02nXS9m!wv$g02obS9n!vm$oQ1C!#=G$oQ1CQ96!s9'!%<k%!s=%!#;y'!sC%+05J!s1,K!sK&!~W+!sA,IQ2rQ1C!z7$!s$0g030?S9o!s0$1LS9pg032US9qO4S9rO3S9sg033_S9tg034mS9u!1?60!s%[9RO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0O1S:1O1S:2O1S:3O1S:4O1S:5O1S:6O1S:7O1S:8O1S:9O1S::O1S:;O1S:<O1S:=O1S:>Q27Q1~Q!u?8!sI%?O1S:@O1S:AO1S:BO1S:CO1S:DO1S:EO4S:FQ2oQ9kQ9tQ:>!#EF%!sx%!sK%GO1S:HO4S:I!sP%g036;S:JQ2ig037IS:KQ:Hg038;S:LQ1ZO1O4S:M!s~&!sO'9Ig03:;S:NQ1!14/$3O1O1Q:HO2S:OQ!sa-P!t7+;IS:Qg03<WS:RQ:HQ2<Q5IO3S:SQ:RQ:>Q1o!s7&TO2S:U!uC-!sS$1v!t#/V!tb-VQ:K!sB'!sJ/WQ2rQ9kO1O3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]g03=cS:^!}0+!#Eq-LO1!s0,f9!~o'!sB,!~v+!#7h&f0!~u'g03?3S:_!&0A15!-Cq$2S:`O1S:!%}Z$ZQ42Q:`!s>%bQ:_Q6|O1S:!,}K&6}O2S:dQ4a!#g`1:eQ7aQ!,}s'92O2S:f!#69'000S:gQ4ap!#i,':hQ7W!sX-!tA$i!sX1j!-$h%7SO2S:k!-$h+7!06M$!s1$T!#OZ&!s\'l!-$e/7S!-$e3:m!-$e/!sh0!sF$n!,tB<!t^$5DO2S:o!t^,5D!t^+5E!t^3p!t^05D!t^5q!t^0!sh0!sF$r!,ub0ap+05W!ve&s!%Kb%+05WO2Q!-&>05Y!-&>6:t!-&>'5!0#A&S:u!s_&!s>+!-&>65VO!-&>7:vQ!,w=A!#I;?sQ4v!,{5+!,zIA:w!#;x,!{N%1!s>$xf0!{g&]O1O!,qg$;i2J!,~4$9!sr%Ji2K!s7&!s}%Ki2L!s7&!,~V$Li2M8!,rR$0!#G{$Mi2N!s8'!s}%Ni2O!s8'!,vJ$Oi2P!s8'!-$T$Pi2Q!s8'!-$U$Qi2R!s8'!-$V$Ri2S!s8'!-$W$Si2T!s8'!u$%Ti2U!s8'!u%%Ui2V!s8'!u&%Vi2W!s8&1!u&%Wi2X5cstr!s5%Xi2Y4cstr!s4$YQ1n!#3E-_!zX$OQ1oQ42!#Lq$:!y'$zO2S:{O2g03?XS:|!s[-:{Q8bQ1!&2/&!s?+O2S:}!{s$!sQ-O2S:~!#_A$!sC3!tK/!{9$;0O2S;1O2S;2!tH$@;S;3Q:}Q:~Q:}Q;!s:$dS;4!s:$}Q4Kp-0Q:}O2O3Q8f!y4$!-$Z$Cf!|r%F!s4%Q1Cg03AJS;5Q1]!$&Q$O1i2Z1y!sM$Z!sS%S;6!#6v6!#B>&!u_,Q:{Q;1g03AhS;7!tF'!s%/_!tR0!s19_!sS&!t,$g03BNS;8!t|+C1S;9Q1_!t|&4O2i2[1m!sc$[i2\1n!s1$\S;:Q1`Q1`!tu'`O2S;;Q:zQ;0Q!tl85O!tlE!sJ$!tl+Q!tg'Q;9Q5O!tb,!t]%!tX'<!x:%Q8jQ:yQ1og03CUS;=!#SH%!sw&2!z&$!tD88g!t>&42f0O!#H4&FS;>!$,',S;?OBOBS;@O<O6Q:aQ:bQ:cQ:dQ:eQ:gQ:hQ:jQ:kQ:lQ:mQ!#7}=:oQ:pQ:qQ!#6i1:sQ:t!#8C%!zU%A!#8C+;0!#8C';1!#5f1;B!#8C/;0!#8C3;C!#8C/!sh0!sF$D!#7K+!#6s&S;E!#7K/V!#7K9X!#7K8;Fp-0p-0!xy6!#H7$4gg03D:S;Gg03DfS;H!zB%EOS;I!sM$tO2Q!s<$Q!s7&!#V\$O2S;J!s9'sO2S;KO3S;LO3S;Mg03F8S;NO2S;O!t5%Q;G!sm1vO2S;P!s:1uO2S;QQ;KO3O3Q!sf%R!sf'!s/+O!s/4!sJ~!#;$&O3S;S!#JP2!s$1!--J+3FdS;T!uO$!s+-!#[U%f3Q!->z$6O2S;UO4S;Vf7!sJ&!s@%5O2S;Wf7!sY'O4O4f1!ss84!sY&7O2S;XO4f2!s[/S;Y!-5=`!$57$RO2S;ZQ4vQ4}!-0&&;[!-4o+!t$8g03GBS;\!-6[[!tJ$23O2S;]!#^W%7XO2S;^O3S;_Q52!sJ'pO2S;`!#?2'!t&E;`!sw'cO2S;aO3S;bQ52Q;]!-6Q&7S;c!uXFfS;d!uXV}!t;$!u%'S;eg03HJS;f!s[7f9O6S;gO7S;h!taBQ!t\^!uq'S;iQ!tW::O6S;jO7S;k!tWD!xgb!#OE&2S;l!#dE&IO2S;mO3S;n!v^2!t#B!xK&l!xK-p!u7w!tf&]!zIH!{%%!tc0q!tcC!-:pE!sw+S;r!suc!|q+14O2S;!-E4';t!t$a!-At&;sO3!-<t3c!#6l$!-E_&S;v!{[}!uT&7O2S;w!t?+x!x#Bw!sa$s!x#-y!tq+!tZ^!v},z!#MTD~!-D,+S;{O7S;|O8!s$%S;}!s1'O8!-DJBi2]4__x!#BN$]i2^4__x!#VG$^i2_4__x4!s4$_i2`4__x!#aA$`i2a4__x6!s4$ai2b4__x!&[D$bi2c4__p!-O^$ci2d4__p!t0%d!#?w>!#OH$4!#c&$;~!$C9'f6Q7XO2f7O!&U>%f7Q7cO2f6O2O2S<0!#K['f8O2S<1f9O2S<2Q1XQ<1f;O2S<3!st,5!#3P$<4f:!sw+:!#8Y$<5f5!sz%6!tL/!sV%7!sV1XO2S<8!tR'9!#DG$f7O2S<:!t\&:O2S<;!s@$^f8f;O2Q1eO!&jq+!ti%<Q1Yf;f9O!$5{%!sX$f:!$Fs%!#CW-!s+V12:!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$df0Q7YQ7e!#ze,1S!#E?+p+05]p+05^p+05\!#M5%_O1fEfIp!-58%22p!&0u&6p+05Ip+05Np+05Op+05POC!zC$!-Jn$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wi2e!#Rx&!#Tj$ei2f!s8'!#Tj$!-Wh$X!s+$YO4O3O6O8Q2GQ3}!,[n$<=Q<=!#oB&?Q<=O1S<>g03HnS<?!#`A%N!#oW$g03J4S<@Q!#iC$PQ!#i>aK!s1,LQ!#i>-M!#id1!#i>8Q9oO3Q9pQ9qO4S<AQ:>O2S<BQ27O2O1Q1~O4Q40Q<=f0O2S<C!#qU%Cg03K>S<Df0O1Q<@Q<AQ:EO2O3O2i2g2bs!}x$gO2eQ!#l5+Q9rQ:FO4eQ9jQ9kQ9sQ:IQ:\Q!#c_-!$'<&!xt$If:!#cU$!s3$!~V+!uJ$!#cK+!#OD}:uQ:vQ:wQ:x!$,@$Z!#\%&!s+$!zLr!s+$!z$&!#`2%IQ:{O2Q:|!s3'!#YN-!s:$O2S<EQ1]!sT,S<!$iw%!s>-;1O2S<GO2Q;3Q<EQ<F!s+$GQ;4!s/$E!#Xw%<E!#XwA;!}Z,I!#T6$!tT&!#X>$Q!#Sw~!wY$;AQ;BQ;CQ;DQ;EQ;FQ!-ZRW!-YL-!sH:0!#=@+|!#;dDS<H!}Z$<!#8+%!w7$I!#7f+2O2Q1]f2!#7R8!sg$J!yz%!}w$E!vu%!#ad$!z+}e!s+$!#5:;!#52-<>Q!#4}2Q<BQ2:!#31+!#3#+Q!~z1HO2S<KO3!#ZK%!~w7I!~w1MQ:[!~7~!~7%!yPY!y-+g03L;S<L!#CMUs!#S%0<MO6S<N!yzEO!yz$4!#A6%!$/7%4D!yd7P!#4`%p+05GO!-_{-!#4e~!$bt%CQ<@!xE$!xh$Q!s4'!#uP%2S<RO3O1!xs4M!xs1PQ:Zp+04n!sz1OO2Q<RO3!se4P!se1UQ:Y!yZ~!yZ+!y]6!#ZB-!$+/$!#Yb'S<S!yyC!#Rp]sQ;mO3S<T!#Kz,!2Db%2S<UO!#XHL<UQ;^!-ge$!#K6+<VO7S<W!#5p+!txV!tj&!t3'8lO3!teRm!te&!-n@'!-iNC!#Kz$S<!/:]%!#I$+0Q5IO2f!$eO&^f1!#H}%Y!#A%$ZO2S<[!sV,1!#IX%\Q1^f2!#v@%!sB&2!-O'%5!#8//!#G}'S<]f0p,1S!}M'44!#8-~!s+$!}M'!$iI'<Q!ts%1^!|\'>O2S<^!u@0Q<^!sL,Q!-y9$2!#7Z5U!|~1VQ:X!#CS/i!$1X$Q1Zf0!$3o6Z!#CK,!$C0`}!#6N/!$@Y;!tF'Q1ZO3!$@d&Q1n!s9$!#sr,5=O2S<_O2S<`O2Q:|Q1ZQ<`!#u'0!y1$a!#lT%<`O2S<b!#BW%!s<'!#v;/9O2S<cO2S<dO2S<e!#Bk%aQ<b!s+$eQ;4!s/$a!#Bk&a!#BkC!tW%Q9gQ<`Q<dQ!#sp^!#s'';;Q<_Q<c!#rx_!#rG-5=Q49Q!#rBM;>Q1vQ49!#rH&!vY$fO<S<gOBOBS<hO<O6!#q3%!vr%i!#q3+<cO2Q<e!#;[-S<j!#q'/<c!#q'3<k!#q'/<d!#q'1<l!zbD!#Zp]!zy+5A!z~?!yr$4OO2!z{'!s+$D!s+$E!#C@O!1gK$O1Q1v!#C@>!#=H&!#CB?V!~f1!$4D'Q9g!s{'R!#=H8WO4eg03L_S<m!se%O2O6!s$/g03M@S<n!s]/!$5o%FQ:]O3O4S<oeQ<og03NMS<p!sn$!t5'NQ<AO3!sX'W!s/'!$6['!$7'&!$7n&Q!$8Z+I!t6,!$6d'!s$%S<qO3S<r!s2%sf0O4Q!tp+NQ<AQ<sO4S<teQ<tg03OaS<!$D1&!$D-%Q94O2S<v!$jp=QQ95O2S<wQ97O3S<x!sG68O2S<yQ99O3S<z!sG6;O2S<{!$[+1S<|!sQ52qO2S<}Q1Qp!$$R%3S<~!sN5!$ss%T!$Jg$=0O2S=1!s\&M!s\$=2Q4RO2S=3O2S=4O2S=5O2S=6O2fGQ<uQ<xQ=6fC!s1$zQ=5f?!s1$|Q=4f>!s1$~Q=3p+05DQ<uQ!sv$p!$YV$OO4!s$,!tk,!vg$Q!#YO'Q!#YObL!s1,M!#YO/N!#Yu1!#YOF=7Q:!'xL'!u$+w!u$&=7Q9uQ:?O1S=8!sL4y!sL1AO1S=9!sL4{!sL1@O1S=:!sL4}!sL1BO1S=;!sL3!x:$!sL-CO1S=!&R[&!%e&&!s$%S==eQ==eg03P<S=>Q=7!ya&o!$a#$g03QJS=?O2S=@!%4`%=?Q1oQ:>O4Q2oQ!s=0`Q=8!s=55NQ=9!s=59:Q=:!sk6NQ=;!s=6TQ=<O4Q2rQ=@!wv1S=AO3S=BeQ=BQ<uQ1XQ7WQ1]!$?5$!%&hH!s%~!s%190O1!s$?S=!wv$D!sLA!s$CS=EO1S=FO2S=GO2S=!1-l$!#A0&96O2S=IQ1]Q96Q!sM%JO2S=K!sM&8=!v^$!|r&8dO2S=LO2S=!0x^$XQ7aQ1!+x;+!si&NO2S=O!t8/!#3Y$2S=P!#]_%MQ1KQ!uY%QO2S=RO2S=S!sY3!so$T!sY&NQ!sQ%UO2S=!'H7/!~0&OO1O2S=W!$90+OO1!s[&XO2S=Y!t-3!uA$Z!t-&L!$J@&!wl+1!'Hn,!s%~!s%?2B!xSE!s$cS=[O2S=\O2S=]!#8?%^O2S=_O2S=`O2S=aO2S=bO2S=cO2Q<uQ7WQ=GQ!$JN4!'Ze%S=dO1S=!/Gt&42Q=d!s>%f!#Tpq!$Ff$!/In%=g!xJ,Z!$Ff4\!$Ff6=h!$6A+!1;j&S=i!s_&!s>+!$6A7Y!$6A8=j!#uE%!#]&T!#EO9;z!$&}:3O6S=kO7S=l!#Tz+z!#SLGcS=m!#w>&!#cc&0O2S=nf!wq$o!s:&!s3$p!#Re3cS=qf0Q7Y!#Rh%23!#Rc~!#Rc/=eQ!y_t=gQ=hQ=iQ!x+u=k!#[8J^O3S=rQ52!$%U/2A!#Bl$!#Z['=tO7S=uQ!/D=Hs!$m<+!#7F$v!sn+w!y?Kx!y?+f1!#VY$f0Q!'W>+=!|C$zQ1]f!#8S&{!yG7|f0Q7W!yG~!yG9O4Q<uQ=KQ=c!s/$IQ=J!y[~!y[x!xRA!%L'$}O2!#`t/Q=kO7!y<J}Q52g03RXS=}!yM'!$v5$jO2S=~O3S>0!#`5&!yLI>1!#3e/8}f0!#`0,ZQ2hf1!t,%>!#_N6cS>3f0Q7U!%Bs&27!#3h~!#3h~!#3h~!#3hGsQ52Q!#3G'!y'K>0Q4~Q!#36'!xeK4!#330f0!'^L%Q1]Q>2!~~$!x[75!'l@$8}!x^$O2S>6!xh~!xh:!#31%MQ=bQ<uQ8=Q=L!x|~!x|$Q=mQ=qf0Q8?!%&W'+01Y!{T~!{T~!{T~!{TP!#5j%>!%%N'!#5aKs!%+L/!{\K7!{\4!tJ$2!#;[$8d!{[98f0Q8=!xe~!xe=!{Q&OQ=aQ<uQ7aQ=N!{Q~!{Q1!$8y-+01_!#Dj~!#Dj~!#Dj~!#DjPaO3S>9!#861S>!$/E+!#CtK>;!#Ct7cO2S><!'o@&>=Q!#Cj7>>f0Q7a!xL~!xL>!{9&SQ=`!s/$PQ=Rp+05>!xe~!xe'!$^r@!$]c,QQ;M!$]B&>?!sE&!s/]!$\[&!s$1S>@!$$R+!$ZpC!$Z8CQ!$X$CQ!$VgE!$UXD!$SiD!$RNC!$Qyb!$[4$sQ4sO3S>AQ4~Q!$Pg'!tJD!#Tm9!$P+G!$S2+>B!#:JP!#OC%Q!#;1'S>C!$O>%>D!$O>L!s+$]!s+$^!s+$_!s+$`!s+$!0$3$b!#3%$!s+$!$NV?;~Q<0Q<2Q<3Q<6Q<9Q<:!$LC%:!$NS$e!$L$+Yf:f;O2S>!2qt%9!#`D$>F!$4}1!s+M!$L1qY!$rA'!&2|$5_p!$L@'fFfJp+01_p!-zZ%4!s'$7p+05Jp+05Pp+05QO!/oD$!#5Y~!#5Y-VQ=_!s/$TQ=U!#=l~!#=l/1Y!v;$!vJ,O2!vL+Q!#=y~!#=y~!#=y5!{`?!#6w~!#6w~!#6w~!#6w%!$a:g;wQ;sO3S>G!#7A/S>H!#7DZ!#e08;O6S>I!#K0F!$a=+>J!#7_,!#7&&!s$1!#7%pi2h4__p!$6:$h!zXB!#7:7!$\Z':!$\Z-fBQ1Yf9f;!#L0&:Q=Q!$\G~!$\G:!s+$h!+C2&p+05_O2S>K!#7R?p+05^!#7W0]!sa$!#7RCO!#7W,!$0[$!#7W~!#7W-YQ=^!s/$WQ=X!#F,~!#F,?!${-;!s/I!${62S>L!$G01!$z|8;WO4f6!$GS/4O2S>Mf6!$GV,>N!$zr;6Q;U!$zh2!#6z~!#6z'!#3Y9e!#3\:8O6O7S>O!t#[iQ;gO7S>P!#7x~!#7xM!$o+,z!#EG$Q!#5Do!#EACHQ1Cf3!$ln$>R!$kx-7X!$l]$!s7&6!$ln$!$kr$>S!#uJ+7O2S>Tf8O2S>UQ1XQ>Tf:O2S>V!st&<4f9!sm+9!#Rg%W!sp'!/y8&<7!sL1XO2S>Y!$lZ%>ZQ<:!tA,9O2S>[!#6a$7O2O2Q<1!#6N{!#F^H!#C-']!#67+!#6,CQO!06~$!#CZ~!#CZ~!#CZ1!yv6!#4oG6Q;WO4S>\f6Q!#4S0V!#4A~!#4A8!#3bD!#3C~!#3CO!#D=C!$}^,!#R0+]!#3g~!#3g3>RQ>SQ>UQ>VQ>XQ!~#%>[!$wG':!#Ak&!#Qd~!}~R^!}~S!$v_%!0A}$!#A$~!#A$-]Q4R!s/$ZQ=\!#QY~iQ=jQ!$faa!$/{ES>^!~s$4Q!$/T0S>_!$eX$]!w6$!$eX~!$eX/!vp~!vp^!0KKJ!#]o-[!#qz+!wJD`Q!$q3&f1!s`$!wQ1a!wQ-F!wQ~!wQ0O4!$Kv1!$Kz'!#>O%g03S;S>b!$K|%R!$K|bM!s1,NQ!$K|-O!$LJ1!$K|F>cQ:=O2S>!0aX%>dQ=!&n4'!$Az'>bQ>cQ:?O2S>!2#2$Q>e!sO>@O2S>!1zH$Q>fQ8d!sO;AO2S>g!sO&g!sx>BO2S>!1qC$Q>h!#d=$!sO8CO2S>!4-V%>i!sO>DO2S>!0b~%>j!sO>GO2S>k!sO&k!zo%2!$M;1!#D6$leQ>leg03TES>mQ>cQ!$M:$8gQ1!tf$nQ3w!$^]%:=Q=FO4S>oQ2oQ!s@0?!s@&p!s@4@Q8dO4S>q!s@4A!sZ&r!s@4BQ=QO4S>s!s@4C!s@&t!s@4D!s@&u!s@4GQ=[O4S>vQ2rQ>nO1S>w!yx3S>xO2S>yeQ>yQ1OQ4ReQ4ReS>zg03UTS>{!{q&S!{qcN!s1,O!{q0P!|?2!{qFQ>wO2S>|eQ>|Q<ug03VcS>}!$[6%R!u%&T!u%cO!s1,P!u%0Q!uO2!}tH~Q3wg03X1S?0Q2PQ:TQ2iO4S?1O4S?!{5$!u9-!sU$Q!sP&S!sP&3O4S?4!sP?RQ!%r7%KQ9LO1S?5O3S?6Q2VO4S?7O4S?8!sfD1j!%o|$?9!s^&:O4S?;!s^EoQ2eO3S?<!s^&=O4S?>!$KQ$??O2S?@O2S?A!$KB$!}p%!+p_&oO2S?BO2S?!0\#%!s=$!$o[$kO2S?D!$Km5!+xx%S?EO1S?F!sy&42Q?E!s>%G!$Kmw!$KG$S?H!t?%!s9$!$Km4!$qy$S?I!$Ju1?J!$Kp+!$K@&S?K!sb&!s>+!$Kp7[!$Kp8?L!$$~[!$K6,!$j5F!$$u&8lO3S?M!#eG&?N!$$bI?O!tx&!$K]&!$wj$!vH%PO2S?Q!#H]3cS?R!$Kh/!{;$!#>0$!#>r~B212YS?TQ?FQ!y`t?HQ?JQ?KQ!x&_!$JYI!$}w$!%JS+?U!wtKV!wt'zQ1YQ<!2YI$S?W!wj7X!$J3/!wj$Y!sz$!#C^~!#C^'!$\2'^Q<@Q>~!$|6$?!$VP%?[O2S?\!#3`$Q?Z!#3_-]O2eg03Y=S?^!s_$TO2eQ2Pp-0Q8r!#58%?1O3S?_g03ZHS?`!#5\-8m!sJ0aO4Q!so%?aO2!&7<,101eQ?2eQ<uQ?4Q?A!#5[/!#9@$<O!$~2'!s8%!tv+!zC~!zC$Q53Q!0qZ%!#\n$LO2S?b!w#$!#M:~!#M:$!uS~!uS$!#M:b!|@ES?cQ!#L`$!|+1S?d!vs-H!#LY~!#LY2!{y5HO2S?e!y}0Q?e!y{,O2e!zz&:S!{k73O3S?fQ!{f;!sE$g!{f,g!{f64!{f%8Q?@!{f$!ts'9J!{_+,1SQ?5!ta+S?h!sM&27!s>$S?iQ1HQ2Pg03[RS?j!t\+1QQ9JO1S?k!%@N$2VO3S?l!|L~!|L'!$a\q=tO7S?m!#XD+!%$W\!0zM027O2S?nO3S?o!#8]'p!$@&I!si%!wI%q!0z#2!#UjD?!%:\$XQ=nQ=yO2S?s!zc/f1!tl&tO2S?!#5q$^f1!xy/!|g1v!%6|'2!ta$w!t<$!#4[~!#4[$<uQ?iQ?!%,UD!vt@?nQ52Q?q!$:1&!vZ:Q?i!%,1&S?xg03\RS?y!#LY+JQ1~!#@/~!#@/`!#E3+?p!#?ZJz!#DP+?u!#?O6{Q!#D'~!#D'-!#D$~!#D$~!#D$'!}q%?o!#H~%|Q!1+jN!wW'}!#D3/1^Q?tQ1oO!1+d4!wg'~Q!#D$~!#D$-Q8bg03]gS@0!&$,&!'3Q%!1%1'!#D/$@1!&Z3+@0Q42Q1Yg03^AS@2!s`,!sX&9P!'3Uk9QQ52!'3ME@1!~D'O4S@!'2n,9J!'2g-1^Q9JQ:yO2S@4O2O2S@5p!-2i$g03^cS@6!s^-sQ1<f1O2S@7O2S@8Q1]Q@7Q@4O2S@9!#_%$!s<+!t%%1!-Iv&@:Q;3Q@8Q@9!sJ4!%=y,oO1S@;O2S@<O2Q;5Q@8O1!%@p@@7Q@7!%>G%!tg%=Q@4Q@<!%@{9^!%@{E^!sS&!&4#41^!';4%@>!&4&3@?Q9JQ9J!s]&9JO2S@@Q:yQ@;Q;?OBO<O6f0O4S@AQ@:!#W#5T!#W#%@BO1S@!#W`$ZQ42Q@B!s>%D!#W#w_!{;&EQ>K!#Vu2a!${d6@F!#Vr+!2|p&S@G!s_&!s>+!#Vr7^!#Vr8@!%HI$!#4l4!%RmE!#@\U?oQ52Q!%ROI<UQ4~Q?|!#@&'S@I!#B&`s!tLT=r!tL-J!#{hH!{Y'!#AK$^f0!#AH$@K!$p|$]f1Q1^Q@K!}]-L!sT%f1!%bo+<Y!sA%M!#7B3]f0!~t&C!1';$fAO3S@!#7/$!#7S~B212Yi2i3Hx!#5=$i!}A&!'@Q%O8!#qA2!#TV%!uv%O!#Kt+Z!#D>-Q1XQ!#J'&Q!#I~0@OO1g03_JS@PQ2hQ?5!%ok%S@Q!#J8%!#L^%!#L;/?6O4!#Lf47O3S@R!#Lf;!sE$S!#Lf'@S!#Lf58!#Lf$;Q??!#Lf/!#d-&jO2S@TO2Q?DO2S@U!sH'j!%WF$@V!u\9TO1S@W!#L\,@X!#L\~!#L\^!#L=p=~O3S@Y!#L2&@ZQ?U!#KJE@[Q1CQ!#K?3!wE%\O2S@]Q?W!#K01@^Q!#J{~!#J{2@VQ@X!#?]`=~Q52Q;m!#?]CV!#J{'@_Q!#Jv,@T!#Jv~!#Jvm@Z!#FEI@`!#Jv+@]!#F55@a!#Jv~!#Jv~!#Jv~!#Jv>@Y!#Jv$@b!#JvV@c!#Jv2@\!#Jv?@d!#Jv~!#Jv0!#HQ-@T!#HQ1@T!#HQ%e!#<W$f!#HQ%Q!#HL'@T!#FY%g!#HB&eO2S@h!#HB%g!#Gv+@T!#=c,iQ;3Q@gQ@h!sJ3!#H2$j!#H2%g!#H2H@=Q@eQ@j!#H#_@?!tN$T!#I$&TO2S@k!#GK7lQ@iQ@CQ!#Fts@EQ@FQ@GQ!#EK~!#EK5@Y!#C}S@b!#C},!#;8+!#D0\!#:9$n!#D00n!yK-oQ!#Cp6Q!#C\~!#C\-!s+$!#CUJ!uC%pO2Q?]!{r&!#@g9pO1Q!#C@$5I!s]$O1S@q!#C@>9!#C@6:O3S@r!#C@;!sE$s!#C@+s!#C@5;!#C@$>!$@u%1XQ!$$1/2e!#hx+@t!ug'o!s>$S@u!uT8?BO1S@v!%f%$!#C=$w!#C=~!#C=~oQ?N!#gfO!v7%x!#gfT@yQ!#CB'?Q!|/&1!wG/!#C<0z!#C<~!#C<4uQ@w!#C<`8lQ52Q@x!#C<Cu!#C<+{!#C<-?BQ1vQ!$$@~!$$@~!$$@,!#c>%MQ5;O3S@!#c>W@!#c>4P!1h|8!#?F&!#c>~!#c>3Q!#c9-v!#c9049O2SA0!#c94Q!#c49vQ49Q<f!#c4h5;!z?CA0!#c4,A1!#Aa+?B!#Aa1?B!%|j$A!#:K$A3!#Aa3?B!#Aa$A4!#A#%A!sO$!+R$%!s<+!sr%4!'X[&A6Q;3QA4QA5!sJ3!#@M,49O1SA!t+$8!#Aq$A4!#AqKA2QA8!#Aqb?B!u,$K!{5$BO2SA9Q5=QA7Q<g!#Aq,A:QA6!#Aq~!#Aq~!#Aq7?M!#AqT!#`>,A;!#AqfoO2SA<!#Aq/A<!y[-=!#Aq~!#Aqe!$3x-!#;,,Q1XQ!#?@:[!#An'2e!#DS$1SA>!#An><!#An6=O3SA?!#An;!sE$@!#An'A@!#An5>e!$S4/g03_jSAA!sw/!$MJ$!sz$O2SABQ?1Q2oQABQ?3!s/'7!s/':!s/'=Q2rQABO1SAC!$GU+SADO4SAEeQAEg03a9SAFp,2fxQ1qg03bKSAGQ1r!s%~!s%}:GO1SAHO1SAIO1SAJO1SAK!%l;>!s$ySALQ2oQ2PQ2i!s/4VQ2rQ2P!$L7&SA!$Wd$?Q=?O1Q40Q=?Q:EO2SAN!s?6HO2SAO!s?6!&-/&Q2r!sA'O1SAP!t4'QQ=AQ>xQADp+05UQ!$Nm[P!s1,QQ!$Nm-R!$O;1!$Nm8SARQ9o!$Nn$Q!0\9&5SQ2Mg03ceSASQ:LQ9\O1SATQ2oQ=?Q9u!#=a$!s4,!&{i%!s9'=8!sB-uO1SAU!s7-vO1SAV!s7-{O1SAW!s7-|O1SAX!s7-}O1SAY!s7&:>!t5'9!s8'!%uT&!1{z%AZO1SA[!sD'O!sp,9x!u-/9y!s40z!s40{!s40|!s40}!ua,!~>$=?g03gLSA\Q:EQ=;O2SA]!sH'<!s_,:2!sm/:3!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<O1Q2r!zY%3!s$GSA^!sC?_Q2og03e4SA`g03f@SAa!$S#%1vQA[!&%E$A`Q!s=&jQ1~!'D4+!sB0!'H3$A]!&%a$A`O1O3SAb!t6%cQAHQ!$[=$!$]2'!$\y'!$\h'!$\W'!$\F'!$\5'!$[|'>vQ!$\,11s!&&J%=E!y`%d!th%!sJ0!#FH%!sB8t!s=9u!s=9v!s=9{!s=9|!s=9}!s=9~!s=89R!s=9!tX99w!s=9x!s=9y!s=9z!s=9!u\99!u\99!u\99!u\9:0!s=9!w{9:2!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=%!$d=4!s$SSAe!s93Q2oQ?0Q:T!s/'S!s/&?6!s/'9!s/'<Q2rQ?0!#<`+f!s,%gQ!#B7'?0O2SAhQ!$_Q$!sv%:TO!~l%hO1SAiO3SAjQAf!s[&!s%%=?Q1CO2SAk!'q[$AlQ=?O2SAmQ3wQ!s4$!s/$kQ8gQ3w!sV%!'Qm$O4Q1vO4SAn!#4B1!saA>Q2:O4!#zh$:H!sYK7!sY+E!uK&m!v,%SAoO3O9SApQ<sQ4KQ3ug03hZSAqQ3}!&CD$2SAr!s~$!s9+Q!sU$O4SAsO2Q1HQArg03iiSAtQ1qQAGQALQ2VQAMQAQg03k0SAuQ2K!#?j%!$2<$ARO2QADO5Q!&DU&8QAsO3dQ4yg03lBSAvQ16f0O1Q16f1O1Q1!&<\$6f2O1f1f0!&HK'8sf3f2O2!s/%1O2O3SAw!#Kz$!sI,!%vL$!s/$0O2!sc&6f3O1f!2`M,SAxQAw!sB&4O1!t$$!sB&g03l`!+IP%3f0n20!#IE&12!s-%0i2j2b!#Kr$ji2k2b!&};$k!s+$\SAyQ!uM4A!1Q~$j!s+$k!s+$\SAzf0Q1<Q2LQ1QQ2KO1SA{!#S%%2K!w=%!uM$!sK%!uO$Q1<QA{O2O3dO4i2l1HpB212lSA|f4f3!u/&L!'l9+1Xg03mDSA}!$l<%V!$l<bQ!s1,RQ!#DM-S!sL/PQ!$l<GA~g03nOSB0QApO1SB!xb&XQ!5f`&Q!5f[$3oYSB2g040gQ=Ag0425O2SB3QB1O2O!5eR%B!&f~$=Q1I!xy%SB5!&Hm%X!'g~4!v:$43>SB6!#NJ%TQA~QApO4!'o\4V!#FF%T!++j00!&DB%A~g044HSB7!u>&8O2O1g045PSB9QA~!sb$g046]SB:!sJ&;O!-0-$!'kE&!yW$2!+6J-1XQ!x#+W!x#cR!s1,S!x#0T!xM2!x#GB<Q!wr0!wA+!w8+Y!w88Q!w3+UQB<!w3:!,/C%5U!w39B<Q!v~%QB9QB<!ss&!vl9!'u'IY!t@&!4zj$SB=!'u',9]!'rc%SB!1<f%!+2%/!2&[$SB!1r'$!'p3PY!'ri'!,#P+5W!%4c$UO2SB@O2SB!+9GDWO1O1SBBO!'rlD!4zP9B@!sC-!v_%!#gB&!ub1!|v$C!u_XjQ2kQB!+9MK[!}x%DO!+1SK!|?1Y!|?cT!s1,U!|?0V!sL/S!|?JE!|?=!uZ3!|60WQBE!|6/!zZ-!{w+E!{w/E!s\&!{w3!v;0Z!v;cU!s1,V!v;0W!va2!v;HFQB1f1!v;5!x{+\!x{%G!vG>XQBF!#3W9Z!~=&X!}~&H!~=-!va&F!va/F!sv&!va1!#3RI!-gs%5!-gs$SBIQ!#3>0!#30W!-fb'5!,%=+5!-fb$5YO2SBJO2SB!,Z3C5[!#30$L!#30EZ!#309J!sC-!}D'SBM!#33+!~}U!-f]+B!,Z-/SBN!#3$>_!y'%O!y'1SBP!#3':SBQf0!{k,\!{kcW!s1,X!{k0Y!sL/V!{kHQB1f3!{h51If6!u]%RQ!u`3!{e0[!uK&]!uKcX!s1,Y!uK0Z!uq2!~8HS!#4j/I!}/+4!}/'S!}//S!u@%!}/3!v257!v2%T!xx&`!s5%U!v>>\!v>&^!v>cY!s1,Z!v>0[!vd2!v>HV!#4a9^!#3L%\!#3L%W!vX+5!vX'V!vX/V!sS%!vX0!#4_I!-o+%5!-o+$SBX!#4_f!-ms'5!,+z+5!-ms$5]O2SBYO2SB!,5pC5_!#4_$[!#4_E!-mv9BY!sC-!#4_+\!#4_^!-mn+B!,5k/SB]!#4_>c!ze%^!#4_2_!#4_<`f0!{b39!sl%a!s{&b!#H7A_!{_&a!{_c\!s1,]!{_0^!sL/[!{_Jb!~w0X!{E+8!{E'b!{E/b!u@%!{E1!u\/`!u\&b!u\c]!s1,^!u\0_!v&2!u\Hc!~=:b!}&&`!}&&d!uv+9!uv'c!uv/c!sS%!uv-!~;J!-sq%5!-sq$SBe!~;g!-r`'5!,/5+5!-r`$5aO2SBfO2SBg!~;Dc!~;%h!~;F!-rc9Bf!sC-!~;,i!~;_!-r[+Bg!~;1j!~;?!-r^5SBk!~8=lf0!z},!%RI&d!z}c_!s1,`!z}0a!sL/^!#?yH!}X/e!z`+<Q!&yI-e!u$c`!s1,a!u$0b!uN2!}#Hm!|D/!to$c!|D1!|/3!2Yx%5!2Yx$SBn!u^+=Q1Q!#zG$Bog047fSBpQ!s%$!sV%?kg048nSBqQ1~QBfO2O3Q@WQ!s6%1ZO2SBrO3Q@v!s9$vQA!s9$s!t[+SBt!$5='!w+&!tL2!w++f!w+ca!s1,b!w+0c!wR2!w+HuQAT!w++u!v,%Ac!w+>!,<O%5!,<O1>QBoQ!vt/eQ?k!v_'!#3_&d!~`,!w$'!vu'!vj,!},%ef0O1QBtQAyQ!#e6&9]QB!,4h&9\!#e-19]!#e-'Bo!#e-%!#e%%Bv!#<a&J!sP$\!6cx&<!sm$dO3QBoO3SBwQ9dQ1=QBo!~n$!uq3!-}K%5!-}K$SBx!ut+@f0!us0g!us6!-|l$5d!us9SBy!uv&i2m1!&/1$m!#]J%O6!tZ5!0cj%5!0cj1?!vC$!tX-f!tX6!,?7$5c!wM@g049kSBz!#:9Fk!t[&i!v7&{!#:9fk!#:9'!-z%+5!0[z$5gO2SB|O2SB}!#:9Ci!$1b%!#:6Bh!#:69|!sC-!#8R+!#:3\k!#:3+}!#_$Jmf!+iRIf@QBz!wp>!2]`%5!2]`$SB~!yP+A!#dM,C!#]t%!6[1:AO5SC1!xH\!2]#'5!0aD+5!2]#$5fO2SC2O2SC!-~E%!#GS'BQ2ZO2SC4Q2]O3SC5!sD3_O2SC6!xj0!2]I5!sR%bO2SC7!xt6!2]S0!sS%!tb$8!x~&C2!sM-!#@4%C9!y%a!2]U+C!-~sB1If!3Fh$C:!y2&!2]^CQByQ<u!#:6&!#4c,Q9]Q!#3}'!x^?@O5SC;!x^\i!#4@/h!#4@5!/2Z$5eO2SC!3Gt$C=!#4F&SC>!#5{'C?!yO&gQC<O2SC@!y;2A!y;&A!y;&B!sD3!y;$C!y;0gO1O1SCDO1SCE!yA2A!yA&F!yA6fO2O1SCG!yD/A!yD&H!yD'<!sP-I!#3G2SCJ!yGYiQC?!yH'!/v1$SCK!yK$SCL!yN'SCM!yQ3B!yQ%N!yQ&k!s5%!#_]2CPO2SCQO2SCRO2f0Q<uQC;QCRg04:ESCS!y<8!tf$f@Q!6_W5sO3O3SCTp+05]f8Q4yO:!s{$JQCQQB?Q7R!#nT&P!$HG$f0Q4DQ4Rn0112m!+eZ&i2n1e!{;$nQ1OQ2Vf0O6SCUQ4Dg04;ZSCV!#4=V!z]0i!z],C2!zI%W!#=C3CXQC3O<QC9O2f0O!%Q9$li2o3Hc'!to$o!uV$MQCPQBCg04\bSCY!teC!vl+!3=K15iQC>Q!xP$Q?Bg04<9SCZ!st_=!yN%Q@Tg04=RSC[!stS!v^&,2HH!sz$!~9$!}Q'Q9Jp+05_Q@@OCQ@kOAQA9OAi2p2_!$O=$p!zY%f:f1g04@TSC\f1QCTQ2tQ4yf0O5O2i2q2Hr!sU$q!s+$0SC]!%y`-i2r3Hms!wD$r!wJ's4__rc!s4$!'vc$ri2t4Hinv!s4$t!%:\$n211100001012!s/$0!#I7$li2u3Hf!tE%u!sSEv2H!6ew$v!sRC!#=8%!sL&0!sL-12F!sL$212ni2w4Hsok!s4$wi2x3Hf!%[{$xi2y3Hv!s3%yi2z5Hpin!ut%zi2{4Hsc!'vz${i2|4Hsc!sy%|i2}3Ch!v1%}i2~2E!s?%~!#Vx>!+r,:Q2VO1Q9XO2SC^Q9[Q!+p7KC!,^U%!+mp4C!,\9%!+m$'!+lW<ei302H!vp$30f0O1Q3|Q9cO1!'^|%!+l?$3|Q9fO!$1E$IQ!#JE$9e!&AB$C_!z1$AeSC`!%=#%!6JG&!'kb+1y!sS&aO1SCb!s<&!sT%EO1Q1^Q5OQ1yg04BFSCc!sA/!3JY0!s:-!#6e&Q!3Mc&!sB+Q4!vF%!%>f0F!%?>&C!&$/%Cd!%>v/g04BcSCe!sU2Q1]!u6&2SC!/`8$!s7%!s~'!6@<&SCg!$e<$C!#Xl$!s~-CJSCh!sU2QCa!u~&!uf+!6:f&!vK$!sc+D0SCi!sH3!sc+!tU+I!sA'!s5+!v?+!t/+!sJ+!s_/J!s;-C`!#S%+1o!x10o!x1&jO1SCk!s<&!sS,!x0%oQCc!sh1SClO2Q9!wv2!t31!'cB%!sT$mQ1XQ:fQ1]Q92!%DY/QCe!s^6!0_Z$SCn!w`'o!t;$Q1Y!sf$!wN-QCh!sf2Cj!wH'l!w9-QCi!sN;9!3;8,!sT+l!s@&!v]$p,!%x{%Q!vB'!s8%!v=,!sH+SCoO2Q91!v80!sf-!v$%i!v$$1!v$3!sN-!up/!'4c%91!up3!sV-!uk+o!uk1!sI691p,1S!sJ,!#YQ$1!ua&!&>;$!ub0!%yM$!uc-!%y^'O2Q?I!ua1!sB+!ub&1!%JD,!%J`%CpO2SCq!}d$p!uz4!sN+!u{0!sg%`!sg&r!}J&r!v04!sK+!v1-!u#$!%Kh$!v;2!s>,!sT+!t7%b!t7&s!s3$!}&-!sC,!sS,c!s6'f5Q4Kg04DVSCtg04E<SCu!{l'!v0$eSCvO1Q!%bm$1]!$h=%O2f=Q!s?'<1Q1]f8!s?'E!s?+!6uW'!s?%MQ4KQCtQ!t0&!#6P$4OeSCw!sV%!6N\'!sA%!%PV4!/OI$2SCxO!&}@$ZQ42QC!4O1$!$mg%!$m[]1!$oh32oQ4gg04E]SCy!&zp$g04FISCz!s1%G2!s-&S!'yc&C{!+Yc&~O2SC|O3SC}!&{S%!s\$Q!sH,}O2SC~O3SD0Q;JO3O3Q!t5'!sI&9RO2SD1!sf'|!sM';GQ;L!&|C$D!#Qe$D3!t|%Q!s/5!+[`2{O2SD4!s:'PQ;Q!sz%!st$5!sm<!sA5!t{+!uX+D0!+\K&!sB+!u40!t8%!u%'6!sw'!s/\!$rC$!#d=2!s$3!$rc'!&R3>>M!&_|33O2SD7!&_|-!&RL,>\f2!&Rx4!t//U!s`/!sl1O!&R}E!s=:!+0GV5@!'xw/O6SD8!&EpLv!%$7$g04H1SD9!sw'!%nf$1Q1M!{_$D:O3Q;Z!+$d'O!t0-!$vo9!&UVC<N!sjD!&c;D!&U4f!$xiTg04H!xu%u!'K-2!w7D!&rG,!&pp,<MO!&pjkQ!#5B4Ca!+5h'SD;!#9S$f!#G;+f6O2f3!#<%,>R!sJ&!6d&%!sc'Q<0!&b$+8O!&aZ&8!&bo,!&az+!sF0XO2SD<!&az$!#<x&z!&cZ$]f6!4Cp'!tC$7!#D6$D=!tC%!s+J!${C'!s+$!&Vy5f0f!1t;-1SfVp+065!#E{$61O1f\f]f^fbp!-gG&Op+04^O!3qc$!$|;d!%[L&312H1pB2131i322H6!s2$2i333H!+N4$33i343H1!s@%4i352r2!s2$5i362q!s2%6i373H19!s3$7i383H1!y?$38i393H1!yR$39!sk':3H15!s3$:i3;2r!t9%;i3<2q!s2%<i3=3H14!s3$=i3>3H13!s3$>i3?3H!+Oh$3?!tr'@3H!+|/$3@i3A2!+|+$3Ai3B2q!s2%Bi3C2H!tQ%Ci3D2H!tp%Di3E2H!to%E!s+$2i3F2H!tn%FpB2120i3G1q!s7$Gi3H2H!tf%Hi3I2H!te%Ii3J2H!td%!wa$3!#SX$l!#P[%oQ3|QC_O1e!,=&/3|Q9hO1QC`Q2hQ1n!&34$3h!&y+%yO!&y6&k!#Kh/k!zX&>O!,?e'!sd-i!sd2SD?!|q'kQCcQD!7P5+n!s3,!#K{-!s;&Q4\!#Pl0!t3-j!t34!79<$SD!7:1$QDA!%>I/QCeQ!sI&Q1]!u9&2!#FJ&k!t,3k!t,4!7<S$SDCO!~,$DC!#La3!sI&QD>!#Fc'!sz0l!sz4!7#@$!#M$1!s<'!sm+!ti2m!sm4!7$j$QDE!#Q>-!s<'!sg5n!xL8!#QJ$!sH%o!sH-!#VC'!sA$40!tB&F!#64'!t;$F!#FP&1n!s3,!xA0!s;%!#V/2!s{%!4RA$SDG!sJ$SDHO!x1%!#GN&!x1-!sI%Q!#Uv1!sm%!v-'I!sm&!&2g%DJ!wq5!sI%!#Up/!sj%3!sj&K!v>&!wa1K!s]2!tI+4!s]&L!sG%DL!wQ0!s<&!sW/5!wK/Cf5Q!#J@&!#KJ'!u9$MO2SDNf=!#Jv0!|L%4\e!#Kd1!s>&!#J2-!%s8-!#J>,1!#I{5!#Fj,!#I;&D4O3!#IO3P!s:+;J!s=-K!#Ea'!#IW11|!+~='!#Ha/J!sU&!#GQ$!#Fg+!#FI7>M!&q/-!&qF+Wf3!&qFN!s=:!#DYK!+E?'uO3!#Dd'Q!#D_';sO3Q;l!#DOM!#G$n9!#G$1!uJI!'f\$;l!uJ99Q;wO3Q4s!uJN!u3W<U!u3<!%?ql!%mP$!%?q'SDO!%?tF!41B'!#F#-N!#Ey`Q!}72!#Ed&Q!+JZ$!~y$!#El&5!#El1D>!#E_+!#<l&f4!s[0k!s[$2!#FI0!#Fy+P!#7&'f4O2SDQQ1]f4!#7i&;~!sQ-R!#E/'!#EAOf0f:fAf9p+04?f@f?fFfGp+04@O!,>y$;i3!,AG%3!#@P$Ki3!,AG%3!#@m$Li3M!s7&!#AC$Mi3N!s7&!#D>$Ni3O!s7&!#Aw$Oi3P!s7&!#B<$P!s+$!#B`$F!s+$A!s+$B!s+$D!s+$!#BT%!sJ-!$tA$!s\%G!s+$I!s+$!#B7,!sz%2l!#AK,ng04I7SDSQ1xp!0+e$!#=u+O1SDTeQDTg04JEp+05KQ9WO2g04JgSDU!+,I%!s;%Q1YQ9W!s6$O2Q9XO3!,a~%LQ9^!,cH$!sX+!,_$,!0d[$5LO2SDV!#;A%V!sJ$!$SOKU!%:K,O5SDW!#pZ2f3!#pINf3!,aYZ!0]d'5!-wd+5!0]d$5QO2SDXO2SDY!$5[CSO1O1SDZ!$5^E!0]g9DX!sC-O!#r<%SD[!}7'!ua-!,a[U!0]i+DYQ!$Hx-D!$U4&!$5n7!0]l5SD]O!#t&9f1!+5H'!vj+!0ir$5MO2SD^O2!+Hr&!+GC&Q!&kt~!&kt7!s1&3m!sL&!wa'!s['!x@'P!x@%!$Gt;!#?;%!$Ct/D`O3SDaQ!,[l'!+I8+!+IJ'!+I\'QQ!,Z4'5DQ1jO3SDbO2SDcQ!,Z449uQAHO1SDdO4SDeQ!,Z7+iQ:KQ:NQ1jg04KKQ1xQD!-MS$Df!,ZG,Dg!sZ/g04LYSDhQ=<QA]O4SDi!tC-!t_%~!tC$IO1SDjO4SDk!sg2MKQA\Q=<QDjO2SDlQ!sM%m!tj2g04N=g04OKSD!%1V'!sZ$QDnQDl!%D0&!0+2$!u-$o!u-/p!vN-RQ=9Q9M!%=~%!4']$SDqO3SDrQ!v[%s!u>,!sR&!u>%JO1SDtO4SDu!%03'3SDvO3SDwO3SDxO3SDyO3SDzO3SD{O3SD|O3SD}O3SD~O3SE0O3SE1O3SE2!+\S+Q!,]a/PO1!s0,f=!,]a/!sB$!,]a0Q!,]a-!#kl5P!#kl%E3O1SE4!#ko+E!#j@$E5!&=Dw[!#oh$E6!t?%!s9$!&mE4]!#qu/!#=_%E7Q4aQ!#:;&4<O2SE!#JP$SE9!se&E8O2Q4_!#N\+!sU+>O2SE!,+{6SE;!%mi%!+{Q%!$RX+!+{V~!s+$!+tP$!%dv&!,VY'P!,UQ%Q!,V6'P!,V6:P!ws%!+w?$!sc0SE=O2Q1XQ!sC3;!sX$>!+`0$E<QE=!s+$>Q;4!s/$<!+`0%E<O!+`0D!zY5Q!,UD-!2iE$!+|+/E4Q!yrtE6QE7QE9QE;!+|2/!&Cn'!&s2&SE?!v]&!s>+!&Cn7]O!&Cn7E@!'W5A1!#QB,!,N%~!,N%?!sJ~!sJ~!sJ~!sJ~!sJy!#v/H!s$~!s$$!#w7=;Wf3Q;XO4f9!#vF+9!#w$7!#v{0!,So&8O2SEAO4!#wD39!s]0!sS%9O2!t'/!t71O4O4SEB!#Y,B!#U$VD:!#w72EC!#V8v!#wK%!v2$D!tA4E!tAZ;[O6SEF!#wBe!'[W;>IO7SEG!sg[!,S#;<O6SEHO7SEI!#y/~!#y/]!#Z#%ED!#Z#&EJ!uC;=O6SEKO7SEL!tW+!,Jy0O!'O]hbi3Q4__x8pB013Qi3R4__x!sf$3!$Fg$!'P#&B!'jxE!s%&H!}d$!#y30SEM!s?&5!s?3NQD=!s5-O!#y;%>Y!,Ik&<5!,Hp$SEPQ1XQ<<f=O2SEQ!s3&?O2SE!'^1,7!&OY$ESf!1Om%1^f=!']E$ET!'\V$SEU!sV,8!sV&V!s}%W!sY,XO2SEXf8!sY%Y!#\-+<O2SEZfCO2SE!'Rb$!,K8$E\!8A7$Q1^f;f>O!,K;,fQ1Yf>f!&y1$2;!#\O=!s+Y!#{HC!s+$bpB113Q!s+$R!s8$!'mw3]p!0#}$yO2SE]!'Sk%!#G=-AO2SE!6by$SE_!#|C/!#AA+p!/oW%5bp+05!$:V&\p!$m-$fHfIfJfNp!4F`%27p!'T7%!0AS$Bp+!,Kz%Sp+05Tp+05UOI!{C$!#H%~B212fi3!,xu&!#{D%!#}V/!+yK&SE`!+yN>R!#Yb%!$rh'!'AE~!'AE0!#VR&nQ!#VR@QO1O1SEa!#VRNEb!'27$Ec!,LB/!+{u7Eb!,L3'pB!+{p3QQD`!,L,/DaQ:IQE1!#R'/!,L,&M!s'$f>!,L,+M!#3q'!um$!#Qo,!#JL~Q!#O`2p!%55%B!#O[~!#O[3!uw%!,L9,M!#OQ+!+m3,!#O:$d!#40$!s>-!#O5$e!#O5$=PQEd!s+$eQ;4Q=PQ=P!#O5%=PO!,L+F!wc%!,L++M!#N~~!#N~BE?QE@Q<HQ!,Iu&ap!'`m&NO!,Iu~!,Iu1!#3<:f!#3<FEc!,I~DEb!%~t$Eg!|p@I!|p1MQE0!|0~!|0/<OQ<PQ!':b~!s+$!|&0SEh!,GY/D`!vC&i!s4'!,GY'Ej!,GY1!vN%M!vN1PQD~p+052!sz1OO2QEj!,17/!se%P!se0DcQD}!w5~!w5/!#VF%!&:<S!,ETp!,s6%DO2SEkO3SEl!$@kH!sf'=~O3SEmQ!,EeV!uy&!,E5'!,E'&!t\%n!#D;'2!&SN$Eo!,E1;!,E-+_p+049O3SE!5;o$!#82~!#82-!,E7'Ei!,E7-D`!#<n%q!uL&!$V>%1^QEq!uM&s!s]&!,E=5!zb$Dc!zb1eQD|!#<c-!'Fz$M!-Oy&p!0x6&!s'$o!#<p'3m!#<p-3n!#<p~!#<pA4?!#<p~!#<p:3mQ!,FL%!s3'!,b'13mO2SEt!#<e$!sT&SEu!#e9%!s>-dO2SEv!#e4%tQEu!s+$vQ;4!s/$t!#e4&t!#<}F!ws&!#<}'3mO2!,FL%!,Cm%!weS<iQ<jQ<kQ<l!#k}M!$_b%!#kz']!#kz$Cq!#L#-Q4aQ!#k%%!#d~%E:!#kU:@O2!#kR5!#>/%1!'D/p!$NHE!59c+E!s'$x!#6E'Ex!#4^BQ1CQDNQ1XQ=p!&H%%y!#482!{@%Ap!0IF$!sd$!#@G~!#@GCy!#@GGg!,G,DEb!#xb$!#@D=De!#4Q0gQD{f4!#=p2Df!#<t%!#=]4Dg!sg1iQDzf0Q1]!sa&=<O2!s1&A]!#5{7i!sg1kQDy!#K`/!-sL/!s/+f<!#vc%!s@+!#5z&!sI,!#5~~!#5~=!-uI+!#tQ~!#tQ7!v'+!#tP&!s7-!#62%7^Q1]!sO1SEz!#6%$!sB2!#L+${!#6,$7^QEz!s+${Q;4Q7^Q7^!#6,%7^!#t;D!x/4!&&g&!vJ'!#L8~!#L8F!#_X'!#_[>!#lt%G!$D^1g04PY!s-%QBQ1!,UN$Q;QO3Q;KO3SE|!$f[&E}!sj&!s/9!#mr0!$dcE8!+Ea$8!s=5XO4SE~!#lZ3D7f8!+ER&!s8%>M!se+!s+%EAf8!#l?,!s2-SF0!#lB%F1!#8AB!#kT~1LO2SF2!#kT2F3!tA}2aO!t>54!#i3|!tD&8O2SF5!#IP&;jO7SF!$ERZ!#<\C!&oe&!$H&$;]Q5;!zE$!+qY-SF7!+g}D!#n4[!tn@!&fs$!-Bb+F8QEH!+iZ[!wJFF!+hm'F9QEK!t9F!+?%+!-9a+!#m[npB013Q!s2$!#mE/i3T4__p4!sF$T!#4yGEOQDPQENQ1XQ>[!+YB$XQD!&t]&4Q5Of8!&ba%!,/6'XQ<;f>O2SF!+J;'!$7&$f:O2!95Q&>[!8rX%!+JX%!s:%!+jF$1!-#&6!#kB}!#k<0!s>$Tf0QE]Q5F!#k8%!#jx2!5Qv+!#k&4a!#?C+HfI!+@3$cp!5,=%!#jz$?!#ju+OE!xN$!#D{~!#D{A!#^AI5D!#^ADDj!#DxAk!#CN0mQDx!#BV~!#BV+!{L,!&mHkDO!#y#:4O6!+uBM!#ZO/sO3SF;!$WM+!~lKc!}}-XQ=p!'Lo$Yf1Q1^!&A}$!#YP6!{d%!+oJ'a!$;@,2SF<!{41p+05S!%`#%!#F,~!#F,/Y!#J|&j!#JA'Dl!#JA7m!yq1pQDwQ9d!&fK&P!#Ku'g04QkSF=Q2PQ1Cf0!'^Y+Z!$Ox0SF>!sJ%Q2T!#Y}%P!#Ea,SF?!$E3'2SF@!sn<O!$SE&!wo$m!tc'i!tc/QF=!sf+F>!sX3!&{MB!#@@V9Q!$]C2!&{f:!$E'%!uT+!#~m,!&|#&!u>8!$n[$!u>$e!va,O!va0A!va/Bg04RISFCQ!%E1$F!/J_&!'#2+F?!$iy'!s</AO2!sZ'!19C$!sJ%g04RdQ!t3/!#3s~!#3s/!#JESC|Q;L!#Ix&FD!sE&!s/~!s/~!s/~!$;`i!#ML7D7f2Q!#L}5!#Lk$UO4SFE!#Lu+Wf8Q!#LY&!#LVd!#K]D!#JgE!-5o[;`!,Y]$FFQ52Q!#Jj+!saFF5!,<T$FGQ!-b%-O7SF!+zZC!#H,B4~!'&R,!v=C6!#K7e!v_]w!-9P$FI!v_N!vQ&!+|W&!#JYE!tnV!t`%!-lDI!xn%!t`O!#AQ8F9!#N4G!xnF!tZ+!tXZ;z!#NS1!#PKD!#RA'<UO3SFJ!#Bk'!s$9!#No|p!#NgP!%7O&6!$=%1FK!#tn%D<!+r'&>W!$;M%FL!#NA%5O2QEQQ!$<h-9!$<8$FMf=O2SFNQ1YQET!-_E%!sL+:!->a$!$=3%EXf:!sF$!$<7'<O2SFOQ!$=s$F!#mo%!#>`&^f<f=!#OS_!#Oe|F<!$<+%?!%$p$!$<%4?O2SF!8Np$!$;~6!&O?$4?p!&/_$!#Gl,afFfGfHfLf`p!5d}%25p!1VT&!1G0'5!$o-$O!$r&$!#HA~!#HA,O4!%5j$!#CU3!#G1$FB!#GV=Q!#Cw1!0$+/FRQ!#C`+!0hC$SFSQ9!$x+&93QFS!#C>'SD!se1!$'=~!$'=0!#tgT!+jo,50!#ssF54Q<I!zo/!#l~,f`!#se~!#se,!x^;!xV&R!xV<Q!xV0!#rd2o!#rd<p!#N`0sQDv!$0\~!$0\e!#<_9<V!#9>@!,Vp$!#@I'!#9u,!-Qr_!$1D$DqO2O3SFTQ52Q!$1GI!$19%!so19M!so%!tu,!$1OO4<Q<ZQ1YQ>!0%n$!#8b,1!ts$SFVQ!$1^&Eo!s>%9MO2SFW!$1^>!#6I'fL!$=x~!$=x,!$1\3!#z4%9O2SFX!uB$Q!$1Q&!$1F$FX!v\%!#W-6s!{L1!$rq'!#zN/NQ1~QD_QD_f;!#zB%D!/?t$!|Z$Ea!#z6~!#z6?!$Jo'bO1O1SFY!#z?~!#z?8D_!#z9'!s1$!$o\/D_O2SFZQ1]!sN'SF[!#gf$!s<+;1O2SF\!#z2$FZQF[!s+$\Q;4!s/$Z!#z2%FZ!#z2D!wk$!#y~%D_!$G2~!$G2H!$0%X|!#n2/!#:@D!%Bc-kO2SF!'ho%!$/G'!'b@3!yQ/dO1!%,f'!t$$!#iT~!#iTe!#i3$=9O2!~5%!#i\Bt!#i\AuO4eQ!-Nq$Da!-Nq2!s$/!-M-+!s_$!-Mh'E2O3O4SF^eQF^Q!-Ns1RQEbO!-Ns&Du!s/'!%$+&!%$d'!%%e'!%&='!%&h'!%'8'!%'u'DcQ<q!#Xv4SF_!-N~0RQEbQF_O4SF`eQF`Q!-Ny1U!-Ny$Fa!-Ny=U!-Ny$Fb!-Ny$Fc!sG68O2SFd!-Ny$Fe!sG6;O2SFf!-Ny2Fg!sQ52qO2SFh!-NC%P!sN%i!sN5=0O2SFj!sN&Q!sN%k!+q#$FlO2SFmO2SFnO2SFoO2fKQ<uQFcQFo!-Nv$FeQFn!-Nv$FgQFmfB!s1$iQFlp+05H!s4$k!-Nk%G!,%s1SFp!t`,!v\$Q!$\['U!$\[b!'O3K!$\[&oQ!$\[@RO1O1!$\XNFq!-OK5Fb!u]&FqQ!-OC4Fd!sD-!-O;3!xi$!sD'!-O33!x\$!sD'!-O'3!xR$!sD'!-N{9FreQFreQ=>QFq!y6&AO3SFseQFsQ<uQ!-Im$!-IL$!-I1$!-Hm4QO2SF!$DI%5Q!,f?$FuO2SFv!sQ3!y|$w!sQ&R!sQ&xO2SFy!sQ/!x#&S!#Mi$zQ!%'_'S!-He&F{O2SF|!t-3PO2SF}!t-&PQ=[O2SF~O2SG0!sQ240O2SG!%;v%40Q1KQ=DO1SG2O2SG3O2SG!'_y&!$7r1=FO2SG5O2SG6!u'0DZO2SG7Q1]QDZQAdO2SG8O2SG9!|m%G:O2SG;O2SG<O2SG=O2SG>O2SG?O2SG@O2SGAO2SGB!-GP@!2w_$2SGCO1SGD!tL&42QGC!s>%E!%4Bw!+z;%GF!w5,^!%4B-Cr!#X00SGGQ4aQ!#V:%SG!+{A%QFP!$GT-E_!s\3I!'i1%!,~n'!+wk'8!#GQ~!#GQ5GDQ!vjtGFQGGQGHQ!u^,xQ!-@l1!u^~!u^7O4SGJ!~K$KQGBQ!-@u'!uu~!uu->1Q!-=C2<!xV~!xV~!xVB>4Q>5f0Q!-::,<!xW~!xW:K!xN$MQGAQ!-:C'!{N~!{N/!-:I7^!xZ~!xZ~!xZC7Q!-7F5^!x]~!x]:L!x]$OQG@Q!-7O'!x]~!x]6!-7U1d!x^~!x^~!x^C;Q!-4l6d!x_~!x_:MQ<uQFvQG?!s/$tQFup+05B!v#~!v#-!%C~M!-4ne!s/~!s/W>@!#JC8!s$=SGN!#X-'!%=2D!$&>D!%;KD!%;/f!$#ID!%:-~!%:-+!%8w,!-4Z0!#zQt!%8g[EMQENQEOQEP!#yp%EUQEYQE[QE\Q!%64$=!,b$+1!:P\$Yf=f!-Ix'<!#L`$GO!#xoO!s+A!%68p!6yD$SGP!#y55BO!,;;%GQ!#y56!3'h$4B!#OF%!&w_%dp!%6D'fIfJfKfOp!6G&%28p+04!s'$<p!23Q%!,cK$Up+05V!#y>~!#y>6Q<uQFyQG>!s/$wQFx!#<N~!#<N5!$Ek$d!v_,!-67$!va$V!#9v~!#9v4SGR!#9]~!#9]W!&If19xO2!$?%,GS!sM&!s/~!s/~!s/~!$?%r!#:}D!$OhB4~Q>G!$5>I!#;q~!#;q~!#;q~!#;q%!sj;!,wZC!-;l,!-:>8!#<c~!#<cO!#r0$^f!&&+$!&GL&9!$8@1GTQFKQEM!%0H&!/p@%YQ1^f;!&Ho$!$7L$1XQEZ!%LH$!s0$@!#~D'EV!s=%!sZ$>!sZ%8!#~d,FM!sF1XO2!/q/+1[f!0He'!tI%!#>L%!%MZ&SGUQ!#>4~!#>4[!#>#'!#=j@p!&_D$!#=o-bp+05dfE!#=lM!#=g~!#=g;|QG=!s/$zQF{!#:r~!#:rN!#7B$!%d95!s/~!s/~!s/+>L!#9>D!s$1SGV!$wx=>Mf3!$w?$!$Q=/!$vz+GW!$Qt,E~!%e33!$Qi$SGX!$Qlh!#9a~!#9a+!%b]<;jO7SGY!sg[i!%cF$GZ!#:G~!#:G&!tS:EJQEHO7SG!&^d+!->l0!#9tt!#9nR!$J{$FKQFLQ!$r<$<O2SG\QF!1ID&ESf<!#8\'<!#8|$!%`%$G]!#9G+!sI0X!#9G&SG^!s|$<fBO2SG_QE\!#:+$Q1Yf<!#:G%<<!#8u~!#8u<!#8o^!#OQ$!#8t+!#8hLVO!&XC$!#b$~!#b$~!#b$7!y~E!#5Q9FEf8Q!#5//!#5&0!%t6%2Q!#5+~!#5+t!#4eD!#4F~!#4F+!#4#-]!#4#~!#4#`!#3u$G]QG^Q!#3'$EZ!#E-%;!$V|$eO2!#E'~!#E'E!#D}_!#34[!%jn%G!w^$!#kV~!#kV1`Q<uQG0QG<Q<uQF}QF~!#nR~!#nR-^Q!->}&b!u}$!$S9~!$S94!u\~!u\0`Q!-=0&!u\$K!$Uo~!$Uo6SGa!xQ$4QG;!s/$1QG3!#a:~!#a:5GP!|0'4C!#v^~!#v^~!#v^>!#5U%!%RLk=kQEw!-{oVG2!-D~K!#7q%!#7_%Xf1QD!:Fo%1!sm$!#6?3!%,8$!$9T%B!1a_$!xA~!xA<O4SGb!{0$6QG:Q<uQ7^QG5!#~u~!#~u6!$g3/1h!{=~!{=~!{=D!s%/!#=x;!#S0%!%%;'~Q!%L5+Gc!sE&!s/~!s/~!s/~!#i8r!%N#f!%$Of!$~pD!%K^[>IQF!$zn\;e!%I|H!0c1[!$~pPl!$~pb!0e~B!$~F%l!$~Fc8!%LAH!%#+;!%AW9>O6SGd!%MBO=w!#LJ4!#LP~!$}W+i3U4__p5!s4$U!#5pJ!%MQ'!#Lj$1Xf>!#Y3%5Q5Of9!%ML5<!#l-&!&:T$ET!#kx+!$}T%X!#kj,!%Mm+=O2!#kv$XQE!;,E$FO!$&}%F!$}1~!$}1X!s+$U!#Ms$!%Mv%^!#My6!%My2!#N'-b!$vm+!#M}11h!#N&5@!#N/+!&9m~!&9m,!#kz/G9!,MD%G7QG8!$&c~!$&c6]!$[=+eO1O1SG!9]e$QGep+05S!#Hd~!#Hd~!#Hd~!#Hd5;{!#HdVAd!#Hd]!$k{$]f1!sm$!#Hd<QGe!x=~!x=@!-g'7!s$%!$\//!-g+'!+nx~!+nx0!s1&40Q!$d:7DZ!$d-NGf!-gU$G!-f2%G!-f2:Gf!-gU$G!-f2%Gh!sO>@O2SG!-f2%Gi!-gU9Gf!-gU$G!-f2%Gj!sx>BO2SG!'=v%Gk!-f[9Gf!-gU$G!9Mk$QGl!sO>DO2SG!9Nw$QGm!sO>GO2SG!9L9$QGn!-gU&!sO5AHO2SGo!sO&o!#Qo$!sO8IO2SG!9D#$QGp!ul=AJO2SG!9E3$QGq!}'%!-hx6!s$%SGreQGreQ>mQGfQ!,%F$!,2QsAHQG2O4SG!-hN3AI!-i&$G!-hN3AJQAdO4SGu!,&m;SGvO2SGweQGwQ>zQ!-gz'!+s`~!+s`0!|g'!|X'!$m{:T!$m{Q!-hW$GxeQGxQ<u!-dM+V!uY&X!uYcS!s1,T!uY0U!v#942!uYBU!$pVRGyQ!-ff'Db!-hX$GzO4SG{Q!-g8-VQGyQ?3O4SG|!s?5!si,r!si&}O4SG~!si67O4SH0!$kl$H1O2SH2!-gW-9!4op%@!:W8$!$kY5!2}4$2SH3O1SH!&xu,H!%ZT$H!&xux!'jp%H!&xu,`!$kY/s!$j{1H7Q4aQ!&Wp&H8!sN&E^!&4/:CO!&4/6SH9!&s;+!-7S&SH!1#o%!s>,!&s;7`!&s;8H;!#?v[!-gwYEk!'@9-!#?]L!-gn05DO!#aD:!$nx+:O3SH!8KO$!#Dq~!#Dq-H4Q!z4tH6QH7QH8QH9QH:Q!wy_!,fTI!,vM$!,fFQ!wn'z!}k$!-gh$!wg9W!wg0!']Mj!#DCK!${5'^Q<@QGy!&Fg$H>!yk&!sD$^QH>!8cq%!}>$eQ?^QGyQDb!-^m5GzO3!,Yx+VQGy!,Yx+GzO3SH?!,Yx$GyQH?!,Yx4G{eQ<uQG|QH!-v/0!#8@$!-gR1R!-gR,!z,~!z,,!-gX-dp!%#a$!vl$!|c~!|c~!|c:Q?cQ!-fA&!u\$M!#uj~!#uj7H@!z[7HO2SHA!-fJ0HA!-fJ3Gy!-fJ/!-f<-!#<]$g!zB+!-f-6G|!zB%~QH1!#<r,N!tA+!#@A'Dq!z<~!z<5!#:>~!#:>,!%K1+!#:3WFW!#5C:!$q?0f!#Wy~!#Wy5!wi~!wif>!/?CIFT!#:-\>=Q1YQFV!#:-=a!wi~!wiD!#:07=9O2SHB!%O0%!~S'B!}2,!#:0,r!#:06}!#:0=}O3SHC!#:0+C!~l6~!~l$H0!#aT%!-qP$!-N@4VQ!-q8/HD!#:2~!#:2/?rQ!-m--:O2SH!&3u~!&3u+!|i'!-m4$HDQ?x!-'a+V!'FU%!u{~!u{/zQ?{Q!#Fa~!#Fa~!#Fa>Q?}Q?~Q!#DK~!#DK4!-D;%!-e@$@f1Q!-aD:X!#Q/&FO1SH!-_D&42QHF!s>%H!#Q/w!+;;$SHI!t?%!s9$O!'J~3e!'J~6HJ!'J~/DO2SH!;]6$SHL!se&HK!#QF:F!#QF9M!#QF+a!#QF'!0}c&!s>+!#QF7c!#QF9O!#tg/!#9I2!$H262!&%Y+3!'=;1!$V{+HP!#:&B@!$g9C!$H$E!&H9[;Z!#};&!#z595!&<f/@JO8O8SHQ!#yYS!&<;-CQ@LQ!'h<$DQf!-1?%1Yf3f4O2!'hB%^f3Q7!5+1%!wp1R!#<;3!#vz-c!$zF'!'xa$!s0%!-br$D!-br%BfOp+04HO7SH!}]%!~G~!~G/!s+$!-'V7SHT!#fD/!#Oo$27O2SHU!#P&-!-b{CVQ1QQHUO1Q!-bf:!#He$!-bf,!-bX-!sC$!-bJ&!s1%!#=<3H0!-'@-Q!-'9'!sb$!-&b$GzQ!-'-1G}!s8'7Q!-&u+SHVO4SHWeQHWQ!-&n+!,dw&!-#1:!s/A!-#L-!t5'!,CC$!,~x%!-#G0!-#<6DdO2SHY!s?6jO2!s<6tO2Q!-#Y&!t?%ZQ=AQGvQHVp!,AR,!#exU!,StK!#ex&3Q!#ex@V!#exDSH[!-$:5WQ2MQ!-$5%ZO1SH\Q!,{&'!-$5,:LQ2\!s4+!-$0'!-$$'!-#x'!-#p'!-#h'!-#`=Dt!s/'l!s/%g04SdQA]!&ia$!,{w?H]QAbQAKQ!#o?p!#o-'!#nu'GuQ!,qh4!s$%Q!,qJ$DbQ!,qn1DrQ!,qw+!,qe&SH^!s],!,qU-!'dh$4!s=3:S!s=%Ai!s[$H^Q!,p+C=9Q9M!,p+&Dt!,p_I5D!sY+j!sY5AnQDdO4QAoO3SH_!u9$9SH`QF_Q4KQ!,p\3!s@$O4SHaO!,p\%Q!,pW1HXQHZQ!,pR'Gv!#AJ%H[O2QHV!,pR/Ha!,pR$Q!,lc<!,[/~!,[/:!}N'4Q!}N8BB!#p<NHbQB0QH`O1SHc!,m&7QB2QB3QHcO2O!,ln%Hd!%`u%B5QBGO3SH!1@:+!,[t4HbQH`!,:~+!,[Z+!,_=&HbQB7!tR&fO!,5D%Hb!sd%B:!s@&gO!,l4N[!wUcV!s1,W!wU0X!w{945!wU9!#5}'X!#twRHhQ!wY0!w</!%jo$!3eb%SHi!wE<YQHh!wE/!'|t,!3ke%5!3ke$SHj!w_5hQ!wW-h!sv&!wO9!'~9>!,W5,1Q9[!,/-&HkO!+o+32V!#T1%lQ!,^%-!sC,!z>$mQ!,]G'!,\s<f!,hx3!,ZQ~!,ZQ0!y''7!y'BZ!y'Tn!y'=BOO3SHo!xz<[QHn!}A0I!x`5n!x`/n!s\&!x`3!vs0!,[-~!,[-0!vs'8!vs9BL!vgPpQHc!,j%,!vg+2vQBUO3SHq!vg<\QHp!vg0!+-?-!vg&p!vg/p!s\&!vg1!|A@XQ!|,1HlQ!,YA-HmQ!,XQ'!,W}<!,e[-`!wnc[!s1,\!wn0]!sL/Z!wn,:!wn9!{c+]!$-<RHc!,f8,!{`,RQB^O3SHr!ww<!,Z9~!,Z98!uz';!uzB^!~_Ts!z80!,Zn+!,fg&Hs!z8/s!uu%!z83!va3!,f^&d!#9H&t!vj<!,[G~!,[G8!vj'<!vj9B[!v^Pu!v^0!,[V+!,fm&Hu!v^/u!ui%!v^0!}n@e!}n6i!}n1!,X+&!,W[<!,bj$!we,!,ba&!74E%SHv!we<c!,V,~!,V,7!we'?!we9FY!wePw!we0!,X[+!,c5&Hw!we/w!ui%!we1!v,/d!,U-~!,U-7!v,'@!v,9Bh!v,Px!v,0!,W\+!,cD&Hx!v,/x!ui%!v,-!zj@x!zj51!,DmTf1QC!6:?8!,C602cQ!,Bl,2gQ!,BP-SHy!|30!tSWLO<SHz!sm&!+?w1!,A|3H{!}3>!yU+f!yU&h!yUcc!s1,d!yU0e!sL/b!yU,B!yU9Ge!#;wO!yR-!,Jx+!,b60i!uQcd!s1,e!uQ0f!uw94C!uQ9!#;Z'f!#;ZS|!{k/|p+05g!{k1!uy%!,SU+!,bQ$ZO1SH}QC!52_$O3SH~!,a^2!sY2!vT+j!vTce!s1,f!vT0g!vz94D!vT9CD!vHOI0QH\!vH'I0p!{A$Ab!vH4{!um+>QH}QC!-<^$!|Q'!,a4$H~!,a4/[QH}!,a4&ZO!,a41[!,a4'H}O!,a4-!}X&!,a1%Z!,a1,Z!,a1$H}O3!,a-%H}Q!,a-6!5Y'%5!5Y'$SI1!u2+!,a-$!sB%!,R44!5XF$5!5XF$3SI2!uZ+!,`k&[!,`k8!7<=%5!7<=$SI3!t?+?Q9[!t@&j!t@,B|!t/%4!w''!,`EHo!t5&m!t5&5!#7Tfo!+Qh'!5Tx+5!73^$5kO2SI6O2SI!8]1C5mO!-k#$I8!#811!+Qh4lO2O1SI9O!+Qk3I6!sF-:!#8[,I;!#8[^o!+Qd'I!8]2/SI!,`T>61!+Qd5I=!#8t8!,`WB!95f%5!95f$SI>!y9+A!#XO+!vX%!,`8$!x;X!94f'5!78s+5!94f$5jO2SI?O2SI!#=2%!,_x-!,_n1!94f%SIA!x;/!,_g7!y:$!-F>%!sL%!,_`&I?!sF&O1SIC!x;'SIDO2SIE!x>_!94j+I!6PO,SIFO<SIG!xA6!,_c&6!94p5SIH!xA1QI2Q!,_f'!#3C-Q9[Q!~s+!v`$;!wp\m!~t&l!#465!5dP$5iO2SII!#30$J!xE&kQIIO2SIKO<SIL!tR$!,^q,!,^g1k!x2%MO1SINO3SIO!sQ-!,^`6!5dQ%SIP!sL'!,^V&II!sF+SIQO3SIRO2SISO2SITO2SIU!#|4&SIV!xCYmQIJ!xD'!-?2$SIW!xG&X!,^b'IY!xG1!,^Y&!5e&5SI!sj$[O2SI\!,^V,I\Q!,^Q=m!,^Q+!=?3@!=>D'SI]p+05a!,^g,IVQI[QHl!s2$LQIUQ!,ZOcm!yD$!xr'!,ZO%cQ@@OCSI^!uQ$BQITg04>lSI_!v;$A!#@0/n!#@0bi!s1,j!#@0/k!sL/h!#@0+H!#@08IM!#@0O`g04?JSIaQH]Q2!4Iq$1!zV$\O1SIbf=Q2ZO!'[~$=QIbO2!3BT%!ux$Ib!#>m'IbQ1=!s@%f0Q2]!#=p&!#@D-IbQ2]!'\q&!,zR2Ib!#@D'2]!#@D0C4f0O6i3V1!+kp$V!xi$OQISQ!wS&C!wS&I`Q!uA&!#`4$1QINf=Q2_!u9,N!u9$IO!u-'A!u-/I8!u-+!sU&AO2QC6f0O6!tI-PQIR!tI'F!tI4b!vd,!$SC$j!wk+!~B%cf=Q2b!ta,c!vt/FQIc!vt+!si+k!si-SIdO1!u+09!u+'g04U!,#:$!sb%QQIdQI!/8q&1!,8D%Q1Q!$ca7!#:8$2SIeO!,JF,IeO!,JF,!$9Rn67!'pS067!$9O369!$9O5!$9L/XO2SI!;W+$!s_&If!$9I:Z!$9I7!$9F'65!$8n%!$9C-65!$9C867!$9C7!w-$!&vY@!$K;?JQ4vQF!/AZB!x\$!&t,0!|Z%1^f0f1O2Q@>O3!$5|-!&|@,p+06=O!$Vf~!$Vf48QC7!|S-!|J&H!|J4f!}m'Qf=Q2f!|2,Q!}m%R!}m'C!{g0:!}m3CO2QC8!t@,!$4^&!sL$p!}{$YQIZQHm!,p~&VQ!,p~-RQ4D!,p~0!s`$!,py$if0O6Q4DQCV!#B<S!#@%%m!#@%+I?!#?m$gQIFO<!,pP+!t?$!#;X$uf:f1QC\f1QI]!,m+-!sJ$!,l~%!%#R-!sh$!,lt%!s+$!,ll%!s+$t!,kcGu!sLH!,lWi!s+$!/SU$x!s+$y!s+$!{`%{!s+$|!#_C>DW!#Nm4!+w5-HmQ!+v;'!+uj<ei3W2L!%:\$W!-tX$YQD^p!2+S$!+ue~!+ueS!#=y:!#=u1hO3SIi!+u:H!2@&&!&oi+!+t5-VQ!+t0,Ij!$1/'3SIkO3SIlO3SImO3SInO3SIoO3SIpO3SIqQ!+J%~!+J%j!vnJ!2Qw%Is!+IVDIr!+IV@Ih!+IV/IiQ:IQIpQ!+A9HIs!+A9DI!2^O%It!tS@I!tS1MQIoQ!+>f1Ih!sp&u!s4'!+>f'Iv!'4I3Ih!+>f/IiQ:PQInp!+>f0Ih!+>f$Iv!+>f1Ih!+>f/IiQ:UQIm!+Bu~!+Bu-XQ<]Q!+:m~!+:m>Iu!+:m-Ih!z,&w!,h#&!sL&w!sL+Iu!+:g8Ih!2X~/IiQDeQIlQ!+-fHIt!+-fDIr!+-f@Ih!+-f/IiQDgQIk!+-f1Ih!+-f$!y]9!+-f-IiQ!#3}+!%=@$!sf%A]!'cP$Ih!&tk$!tU4Ij!'#e+Ii!'#e4!'#[-Ih!#5J&FQIqO3O4SIxeQIx!'#[4Ir!'#['IjQ!'#-4!2No$O3SIy!&~q2IrQIyO4SIzeQIzQ!&{1~!&{1V!#5cI{!&za>I{!&za>I{!&za>I{!&za>I{!&za>I{!&za;I|eQI|eQ=>QI{p!&za+I}eQI}Q!&za=!&z<$!&yo$!&y@$!&xs$G4!%2g$I~O2SJ0O2SJ1O2SJ2O2SJ3O2SJ4O2SJ5O2Q!&pE'J5Q!&jx'J4Q!&eM'J3Q!&_x'J2Q!&_x~!&_xBp!%T5=!zJ%!%c&-D1!&M<,J6!sE&!s/9!%`60!&Ihj>A!'Y\/!$_9C!&%#~!&%#'!&IFf!&HZf!$aU9GdQ!1lo/!&Hv6!&Hp~!'Z-Q1!:[/&3f0!,KL$Q!&Hc'!&^k$!&6G$!,`7%!3;w$Q1XfDQ>E!1An~!1An&!&G1Ap!'XT&!#X:&5dO2SJ7!&%HJ!$$N+p!&^31!&GG%!&%M0!#7{$p+!&5Q~!&5Q7!&]|'J1Q!&]|+R!#4o~!#4oT!&ji~!&ji~!&ji~!&jiV!#4B\!1NRC!1k-[GdQ!1j>E!#56~!#56Z!&lnA[QGUQ1XfH!&CM$!&lb'=!1jRf!#5L~Tf0Q!#5?Lp!&U`;!&7fQ!#5S$!#5G$!#5S~!#5S4|QJ0Q!&7t'I~Q!&2U'4RQGb!%`o7Q1!%`k~!%`kO!#ItHJ8!%`O$J9!#<`$J9!%\>9J8!%`O$J:!sO&:!sO>@O2SJ!&]w%J;!%`O9J8!%`O$J<!sO&<!sx>BO2SJ=!sO&=!%_U9J8!%`O$J>!sO&>!sO>DO2SJ!>J{$QJ?!sO>GO2SJ@!sO&@!%`O9J8!%`O$J!#@H%JA!%`O&!%_U6SJBeQJBeQ>mQJ8Q!$o8s!%^d6SJ!v9$DeQJD!%^`~!%^`H!z\H!%^8$JEeQJEQ!%^8~!%^8O!|gJFQ?1O4SJGQ!%\l0JF!%]W$JH!s?67O4SJI!s?6:O4SJJ!s?6=O4SJK!#Qv$JLO2SJMO2SJN!%]d$?CQ?D!%64~!%64-OQ?R!%8_~!%8_5SJO!uT~!uT0VQ?XQ!%V/~!%V/FJF!#b%$J!=[]$SJQO2SJ!33D$^QJP!1>q,JS!%C-%JF!1>l/?_!%+W-JFQ!1>K&!s1%!%+W3JGeQ<uQJHQJNQ!%P44JF!#gz$JT!%P40JT!%P43JF!%P4=JF!%P4'!s1%!tW5H!tW%IQJMQ!%094J!=\%$SJ!%09+JP!%09IJ!%09@JF!%09=JF!%09'!s1%!u/5I!u/%JQJLQ<uQ!0k>$!0QJ4VQ!0k'/JV!%FO~!%FO/@[Q@^Q!%FB~!%FB8@VQJVQ!0g;-V!0g;%!un~!un/`Q@a!%FB~!%FB~!%FB@@cQ@d!%FB~!%FB=f!%FB'lQ@iQHGQ!%EksHIQHJQHLQHMQHNQ!%CAA!%B`E!0W#+!%@gdoQ!%@/BQ!%?Z~!%?ZN!#6D51jO2SJWO2QJS!#64$!#4Y61QQJWO1Q!0^m:!#64$!0^m,!0^_-!#64$s!#64+!0^Q5JJ!#64$K!%U]%!0^5$!0Eh4VQ!0]z/JX!#64~!#640yQ@z!#64~!#64:uQJXQ!0Z3-V!0Z3%!#AD~!#AD/@}Q@!%S$~!%S$7!0UZ$!0U4$@f1Q!0R-$!#3d~!#3dj!0Pw,!#3dcA=!#3d~!#3dw!#Ew-!0PpC!#3a$QO1Q!0P`:!#3a$!0P`,!0PR-!sC$!0PD&!s1%!#3a4K!0PD0!%L+-JFQADO4SJYeQJY!%KU=AMO3SJ!%&X$!%JqEHY!%J:'SJ[Q=AQJC!0Jm%!%J6~!%J65!#Qv:SJ\!%If=ATQA_QAcQAIQ!#WVs!%GV6QAgQ!09%$H_O9SJ]QIy!%Dn7!s@$O4SJ^O!%Dn9JZQJ[!%Dn+JC!$L`%J\!06B4J^!%Dn~!%Dnf!#V~I_QB0QJ]O1SJ`!%DR>J`!}B$2iO3SJaQ!%DD?J_QJ]!%DD>J_QB7!tD&bO!$oY%J_p!%DD&!s@%c!%DD~!%DDh!w'JdQ!v{0JaQ!%C]?Jd!v^/!%CC5JdQ!vV-d!s\&!vN9QBQ!%Ad~!%AdM!vKJe!vK5!%A->Je!z'0!%A-4Je!vK/e!s\&c!%A-~!%A-W!v=JfQJ`!%@j,JaQ!%@\?Jf!v=0!%@\4Jf!v=/f!s\&!v=1QB`!%?U~!%?UG!#g1HJ`!%?,,JaQ!%>w~!%>w^!x[Jg!x'0!%>O4Jg!x'/g!uM%!x'3!v',!%>8~!%>8]!v'Jh!v'0!%=t4Jh!v'/h!uM%!v'0QBl!%<m$JaQ!%<V~!%<V^!v'Ji!v'0!%<:4Ji!v'/i!uM%!v'1!%<:~!%<:O!uiJj!ui0!%;v4Jj!ui/j!uM%!ui-!%;vA!/dg3!%:U-BCQ!%9u'!%9U~!%9Ui!#6'I]!%99~!%99]!y#Jk!x^/kp+05g!x^1!uQ%!%86-BoQC!8lA$O3SJl!%8a~!%8ac!u|Jm!/sN,J!z1&!/sN4!%8E/BoQC!0Bf$!%8E0JlQBvQ!/qC7!%6y3QBpQI2!/Z>3Jn!s~+!/pV6!%6O0!/p?&I4!/oq9!%6M>I5!}i5!%3c-BCQ!%2s'!%2JOI>Q!/kM&!/k1'!%/L-BCQ!%-Y'!%-03JnQ!%-09]Q!v:+Q!%-0'!/fTWm!vU'J!/f$'Jo!wH,pQIKO<Q!%+7,Jq!u-&!t7TJpQ!%'y,JrQIZO2SJsO2SJt!%'P,Jt!%'PB!/bb$!%&y-JqQJsQB?QCU!$p,&X!$p0V!v%$g!yX4I@O<QID!/a]-!wj$o!tJ$rQIZQBCQ!/aQ]mQJoQIW!/aQ$Q!/aL]mQIJ!%08$Q@TQI^!/`E+!u#$pQ!/_b0!uB$!$qe~!$qe~!$qeX!~G4!$qe-BC!$qeGp!$q_'n2002!$wS$0102!u,$!s'$i3X2b!-q+$!#c;$mi3Y3Hs!ty$3!#cH$!/`IYi!/`I&Ju!/`IOJu!/`I:Ju!/`IL!ur$0!ur$1!uq$12!uq&12n1112\!ue%!s+$!;rEI5!#a2&!70185Ap+05Hp+05Gp+05!701L5!70125!701+5!701$5!701&Jv!-r>Z!701'5!701+5!701$5GO2SJwO2SJx!%GTC!701I5!7019Jw!sC-!x-,!xY2v!-r9W!701+Jx!%GS-!t,&!-r67!701Mei3Z3A!/@h%Zi3[3Z9!s3%[i3\3C!s@&\i3]3C4!|e%]i3^3C5!s@%^!s+%i3_3P1!-Ld$_i3`2P9!s2$`!#3_'0!#4,8i3a2P!t]$3a!#436!sR1b2P!t2%b!sR?2!sR$c2UO!tk$ci3d4UPB!-|a$di3e4UST8!s4$ei3f3US!s3%fi3g3FR!-}=$gi3h3Pz!+o~$hi3i3Pza!s3$ii3j3Pin!s3$ji3k5Pstr!}-$3ki3l2PS!s2$li3m3MO!s?%mi3n1T!s1$ni3o3MZ!s>%o!s9'p3_H!vR%pi3q3HGR!s3$qi3r3_H!ul%r!v@Es3_H7!sS$s!sSEt3_H6!sS$t!sSEu3_H!'<p$u!sSC!xcEv3_H!,d5$v!sSEw3_H3!sS$w!sSEx3_H!yf%x!sSEy3_H1!sS$y!uwEz3_!/pI%z!sSC!s+$p!zbE{3Hfl!xp${i3|3HIN!t-$|i3}4HOUT!s4$}!u>E~5H!zA%013~!u@D403HPBpB0140!sSE13HHD!sS$1!sSE23HPV!sS$2!sSE32HW!sR$3!sRE42HS!sR$4!sRE53Hsp!sS$5!sS=i462RFpB2146i472Ch!s2$7i482Cp!s2$8i492Cw!s2$9i4:3Ho!xH$4:i4;3Hao!s3$;!weD4<4Eout!sT$<!sTE=3Ein!sS$=!ubE>2Lh!sR$>!sRE?2L!v5%?!sRE@2Lw!sR$@!{+D4A2HC!sR$Ap!}[$i4B2MF!s8$B!|8G!}`-!sL?!}YE4C3HR!tY%C!sSC!wNCp!~G1!sL>!~G-!xB<D2Zs!tf$D!sxG47!v/G48!sLH9!x/C!v{%i4E2MP!sX$E!w/EF2M!}E%F!x%H!#6/Ci4G3Hpb!sy$G!syG!#6\@!sy%H3Har!sy$H!sSEI3Hsc!sS$I!sS'1!{X<J4El!5#'$4Ji4K3Eh!s3%K!xxEL3Ew!sS%L!sS=i4M3HS3!sM$Mi4N3HRZ!s3$N!t/EO2H!#8&$O!u>+0!u>;P4AG!#C0$4Pi4Q3AG!t5%Q!vNER3AG!xq%R!ywCi4S5Wlbs!s5$4Si4T5E!5r@$214!$3>$Ii4U5R!s;+!$3M$}!t:$pi4V2AG!t9$V!t9EW4_H12!sT$Wi4X3Rh!xD%X!vXC!s+$}!uoEY4_H11!sz$Y!sTEZ4_H1!s4$4Z!|9Hp!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sLH!#8dipB!#C8h!x>%[2G8pB014[!sRE\2G!y>%\!sRE]2G!y<%]!sR?!{I%^3Had!sS$^i4_2H!#86$_i4`2H!#=w$`i4a2H!#6M$ai4b2GA!s2$bi4c2G!#;h$ci4d2E!|f%di4e3P2!t|%ei4f3P2!t]%fi4g3HR!sM%gi4h3HDI!s3$hi4i1!#?b$ii4j1!s|%ji4k1N!s1$ki4l1E!s1$li4m1!sj%mi4n3lf!#AD$ni4o3beg!s3$oi4p1Y!s1$!u<$2[i4q2m!tc%qi4r4reg!#69$ro").
Qed.

(** + 0xabc (back from the final crc32 call with a0 = the crc): adler := a0, gzindex := 0, status := NAME_STATE,
    + 0xacc *)
Lemma fin_c : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xa8c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) NAME_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]
                               | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== the model facts of a trip and of the final copy ===== *)

Lemma SI_gz : forall Y beg v, SI Y beg -> SI (set_gzindex Y v) beg.
Proof. intros Y beg v H. destruct Y. exact H. Qed.

(** the copied extra bytes are bytes: pending can move past them *)
Lemma SI_cx : forall h l Y beg c, gzh_extra h = Some l -> SI Y beg ->
  (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256) ->
  0 <= ds_gzindex Y -> ds_gzindex Y + c <= Z.land (gzh_extra_len h) 65535 -> 0 <= c -> ds_pending Y + c <= PBL ->
  SI (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg.
Proof.
  intros h l Y beg c EX (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Bs Hg0 Hg1 Hc Hpc.
  unfold Defl6x_2.SI, copy_extra. rewrite EX. cbv beta iota zeta.
  split; [clear - HY; destruct Y; exact HY|].
  dsred. rewrite arr_len_upd.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
  intros i Hi. rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Hlen.
  unfold buf_take, zlength. rewrite length_map, length_seq, Z2Nat.id by lia.
  destruct (Z.leb_spec (ds_pending Y) i), (Z.ltb_spec i (ds_pending Y + c)), (Z.leb_spec 0 i), (Z.ltb_spec i PBL);
    cbn [andb]; try (apply Hby; lia); try lia.
  rewrite nth_map_seq0 by lia. cbv beta. apply Bs. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma ex_trip_eq : forall h Y beg c, c = ds_pending_buf_size Y - ds_pending Y -> 0 <= c < 2 ^ 32 ->
  ex_trip h Y beg
  = set_gzindex (hcrc_update h (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg) (ds_gzindex Y + c).
Proof.
  intros h Y beg c Ec Hc. unfold ex_trip. rewrite <- Ec, (wrap32_small c Hc). cbv zeta.
  assert (E1 : ds_pending_buf_size (copy_extra h Y c) = ds_pending Y + c) by (unfold copy_extra; dsred; lia).
  rewrite E1. f_equal.
  unfold hcrc_update; match goal with |- context [if ?b then _ else _] => destruct b end;
    unfold crc_pending, copy_extra; dsred; reflexivity.
Qed.

Lemma extra_loopm_S : forall n h s beg lft, extra_loopm (Datatypes.S n) h s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let x := flush_pending (ex_trip h s beg) in
    if negb (ds_pending x =? 0) then inr x
    else extra_loopm n h x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof. reflexivity. Qed.

Lemma extra_loopm_stop : forall n h s beg lft, ds_pending s + lft <= ds_pending_buf_size s ->
  extra_loopm n h s beg lft = inl (s, beg, lft).
Proof.
  intros [|n] h s beg lft H; [reflexivity|]. rewrite extra_loopm_S, (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

(** the final copy, HCRC_UPDATE(beg), gzindex := 0, status := NAME_STATE (the inl arm of [gzx_extra]) *)
Definition ex_fin (h : gz_header) (Y : deflate_state) (beg lft : Z) : deflate_state :=
  let s1 := copy_extra h Y lft in
  let s1 := set_pending s1 (ds_pending s1 + lft) in
  set_status (set_gzindex (hcrc_update h s1 beg) 0) NAME_STATE.

(* zlib 1.4 (                  ; UBSan listing                                  , deflate+0x864 .. +0xa9c): the EXTRA
   walk writes s3, s4, s5 and never s6, which Defl6x_H.STEP no longer clobbers (        KEEP carries it); 1.3.1's
   set also had s6 (x22) *)
Definition EX_CLOB : list reg := ([19; 20; 21]%bv ++ FlushPend6u.FP_CLOB6u).

(* ===== the first trip: memcpy (from + 0x870) .. flush_pending, back at + 0x94c ===== *)

Lemma t1_go : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y (ds_pending Y) -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (PBL - ds_pending Y) <= Z.land (gzh_extra_len h) 65535 ->
  getr regs 1 = ((waddr! (AddrU.f_deflate + 0x8cc)) : word) -> getr regs 10 = zw (PB + ds_pending Y) ->
  getr regs 11 = zw (E + ds_gzindex Y) -> getr regs 12 = zw (PBL - ds_pending Y) ->
  getr regs 21 = zw (PBL - ds_pending Y) -> getr regs 20 = zw (ds_pending Y) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x930)) : word) M s6u_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y (ds_pending Y))) /\ HREGS R
    /\ SI (ex_trip h Y (ds_pending Y)) (ds_pending Y) /\ ds_pending (ex_trip h Y (ds_pending Y)) = PBL
    /\ ds_gzhead (ex_trip h Y (ds_pending Y)) = G
    /\ ds_gzindex (ex_trip h Y (ds_pending Y)) = ds_gzindex Y + (PBL - ds_pending Y)
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI HPL Hg0 Hg1 P1 P10 P11 P12 P21 P20.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y (ds_pending Y) (PBL - ds_pending Y) ltac:(lia) ltac:(lia)).
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL by lia.
  destruct (call_mcx regs m1 m Y G E N C h l (PBL - ds_pending Y) _ HDI P1 ltac:(apply ret_ok_even; reflexivity)
              P10 P11 P12 GC GA EX Hg0 Hg1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG Hfr1.
  pose proof (SI_cx h l Y (ds_pending Y) (PBL - ds_pending Y) EX HSI Be Hg0 Hg1 ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL in SIx by lia.
  set (Y1 := copy_extra h Y (PBL - ds_pending Y)) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (t1_a R1 m1 M1 Y1 (ds_pending Y) (PBL - ds_pending Y) G E N C h HDI1 HRG1 ltac:(regback) ltac:(regback)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold t1a_pc in Hms2. rewrite K1b in Hms2, Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  unfold hcrc_update. change (ds_pending X2) with PBL.
  destruct (negb (gzh_hcrc h =? 0) && (ds_pending Y <? PBL)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & A1 & A10 & A11 & A12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 (ds_pending Y) _ HDI2 HRG2 A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (t1_crcret R3 m1 M3 X2 _ (PBL - ds_pending Y) HDI3 HRG3 B10 ltac:(regback) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 (ds_pending Y)))))
                  = crc_pending X2 (ds_pending Y)).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 (ds_pending Y)) (ds_pending Y)) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 (ds_pending Y)) (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y))
      by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (call_fp R4 m1 M4 _ _ HDI4 C10 (proj1 (proj2 HRG4)) C1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & D2 & D1 & Hfr5).
    assert (HRG5 : HREGS R5) by hregs_via HRG4 Hfr5.
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & A1 & A10).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y)) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (call_fp R2 m1 M2 _ _ HDI2 A10 (proj1 (proj2 HRG2)) A1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & D2 & D1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== a loop trip (pending = 0): + 0x968 .. flush_pending, back at + 0x9f8 ===== *)

Lemma lp_go : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + PBL <= Z.land (gzh_extra_len h) 65535 -> getr regs 20 = zw PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0x9d0)) : word) M s6u_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y 0)) /\ HREGS R
    /\ SI (ex_trip h Y 0) 0 /\ ds_pending (ex_trip h Y 0) = PBL /\ ds_gzhead (ex_trip h Y 0) = G
    /\ ds_gzindex (ex_trip h Y 0) = ds_gzindex Y + PBL
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 Hg1 P20.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y 0 PBL ltac:(lia) ltac:(lia)), Hp0, Z.add_0_l.
  destruct (lp_copy regs m1 m Y PBL G E N C h l HDI HRG P20 EG GC GA EX Hp0 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  destruct (call_mcx R0 m1 m Y G E N C h l PBL _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG0 Hfr1.
  pose proof (SI_cx h l Y 0 PBL EX HSI Be Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  set (Y1 := copy_extra h Y PBL) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (lp_a R1 m1 M1 Y1 PBL G E N C h HDI1 HRG1 ltac:(regback) ltac:(rewrite K1h; reflexivity) GC GA
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  rewrite K1b in Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  assert (E0P : (0 <? ds_pending X2) = true) by (apply Z.ltb_lt; unfold X2; dsred; lia).
  unfold hcrc_update. rewrite E0P, andb_true_r.
  unfold lpa_pc in Hms2. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb] in Hms2 |- *.
  - destruct (Hnc H0) as (HDI2 & A21 & A210).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (call_fp R2 m1 M2 _ _ HDI2 A210 (proj1 (proj2 HRG2)) A21 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & D2 & D1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
            eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hcr H0) as (HDI2 & A21 & A210 & A211 & A212).
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 0 _ HDI2 HRG2 A21 ltac:(apply ret_ok_even; reflexivity) A210 A211 A212
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (lp_crcret R3 m1 M3 X2 _ PBL HDI3 HRG3 B10 ltac:(regback) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 0)))) = crc_pending X2 0).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 0) 0) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 0) (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (call_fp R4 m1 M4 _ _ HDI4 C10 (proj1 (proj2 HRG4)) C1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & D2 & D1 & Hfr5).
    assert (HRG5 : HREGS R5) by hregs_via HRG4 Hfr5.
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

(* ===== the final copy: + 0xa18 .. + 0xacc ===== *)

Lemma fin_go : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  SI Y beg -> ds_pending Y = beg -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> ds_pending Y + lft <= PBL -> 0 <= lft ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x9e8)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrU.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (ex_fin h Y beg lft) /\ HREGS R
    /\ SI (ex_fin h Y beg lft) (ds_pending (ex_fin h Y beg lft)) /\ ds_gzhead (ex_fin h Y beg lft) = G
    /\ ds_gzindex (ex_fin h Y beg lft) = 0
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P19 P20 EG GC GA EX HSI Ep HPL Hg0 Hgl Hpl Hl0.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  unfold ex_fin. cbv zeta.
  destruct (fin_a regs m1 m Y beg lft G E N C h l HDI HRG P19 P20 EG GC GA EX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  rewrite <- Ep in A10.
  destruct (call_mcx R0 m1 m Y G E N C h l lft _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) Hpl Hl0)
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG0 Hfr1.
  pose proof (SI_cx h l Y beg lft EX HSI Be Hg0 ltac:(lia) Hl0 Hpl) as SIx.
  set (Y1 := copy_extra h Y lft) in *.
  assert (K1 : ds_pending Y1 = ds_pending Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1p & K1h & K1s).
  rewrite K1p.
  destruct (fin_b R1 m1 M1 Y1 beg lft G E N C h HDI1 HRG1 ltac:(regback) ltac:(regback) ltac:(rewrite K1h; reflexivity)
              GC GA ltac:(lia) ltac:(lia) Hl0 ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold finb_pc in Hms2. rewrite K1p in Hms2, Hcr, Hnc.
  set (X2 := set_pending Y1 (ds_pending Y + lft)) in *.
  unfold hcrc_update. change (ds_pending X2) with (ds_pending Y + lft).
  destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & B1 & B10 & B11 & B12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 beg _ HDI2 HRG2 B1 ltac:(apply ret_ok_even; reflexivity) B10 B11 B12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3 & Rcr).
    destruct (fin_c R3 m1 M3 X2 _ HDI3 HRG3 C10 ltac:(lia)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 beg)))) = crc_pending X2 beg).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (SIc : SI (crc_pending X2 beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    exists R4, M4.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|].
    split; [eapply SI_s; apply SI_gz; exact SIc|].
    split; [unfold crc_pending, X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - exists R2, M2.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact (Hnc eq_refl)|]. split; [exact HRG2|].
    split; [eapply SI_s; apply SI_gz; exact SIx|].
    split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

(* ===== the copy loop from + 0x968 ===== *)

Definition ex_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrU.f_deflate + 0x9e8)) : word) | inr _ => ((waddr! (AddrU.f_deflate + 0xf1c)) : word) end.
Definition ex_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
(** at + 0x9e8 (zlib 1.4): s3 = left, s4 = beg = pending, and what the final copy needs *)
Definition ex_res_post (G n : Z) (R : bvmap 5 word) (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 19 = zw lft1 /\ getr R 20 = zw beg1 /\ ds_pending s1 = beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
      /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n /\ ds_pending s1 + lft1 <= PBL /\ 0 <= lft1
  | inr _ => True
  end.

Lemma ex_loop : forall n regs m1 m Y G E N C h l lft,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> PBL < lft ->
  getr regs 20 = zw PBL -> getr regs 19 = zw lft -> lft < Z.of_nat n ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R (ex_res_pc (extra_loopm n h Y 0 lft)) M s6u_rom)
    /\ DI m1 M (ex_res_st (extra_loopm n h Y 0 lft)) /\ HREGS R
    /\ ex_res_post G (Z.land (gzh_extra_len h) 65535) R (extra_loopm n h Y 0 lft)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m Y G E N C h l lft HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 Hgl Hlt P20 P19 Hfu.
  { pose proof (wf_lbs _ HWF). lia. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  rewrite extra_loopm_S, Hpbs, Hp0, (proj2 (Z.ltb_lt PBL (0 + lft)) ltac:(lia)), Z.sub_0_r, (wrap32_small PBL),
          (wrap32_small (lft - PBL)) by lia.
  cbv beta iota zeta.
  destruct (lp_go regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 ltac:(lia) P20)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & SIt & Ept & EGt & Egt & Hfr1).
  set (t := ex_trip h Y 0) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (lp_fret R1 m1 M1 (flush_pending t) PBL lft HDI1 HRG1 ltac:(regback) ltac:(regback) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(rewrite Kb; lia))
    as (R2 & Hms2 & HRG2 & Hz & Hfr2).
  unfold fret_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms2 |- *.
  2: { exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
       split; [exact I|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B19 & Blp & Bex).
  pose proof (SI_flush0 t 0 SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms2, Blp, Bex.
  destruct (Z.ltb_spec PBL (lft - PBL)) as [Lt|Ge].
  - pose proof (Blp Lt) as B20.
    destruct (IH R2 m1 M1 (flush_pending t) G E N C h l (lft - PBL) HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0
                HPL ltac:(rewrite Kz, Egt; lia) ltac:(rewrite Kz, Egt; lia) Lt B20 B19 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hpost & Hfr3).
    exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop n h (flush_pending t) 0 (lft - PBL) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    pose proof (Bex Ge) as B20.
    exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact B19 | exact B20 | exact Z0 | exact SIx | rewrite Kg; exact EGt | rewrite Kz, Egt; lia
                  | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== EXTRA_STATE from + 0x870 to + 0xa18 (the final copy) or + 0xf4c ===== *)

Lemma ex_pre : forall regs m1 m X G E N C h l,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x864)) : word) m s6u_rom)
      (mkst R (ex_res_pc (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))) M s6u_rom)
    /\ DI m1 M (ex_res_st (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)))
    /\ HREGS R
    /\ ex_res_post G (Z.land (gzh_extra_len h) 65535) R
         (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL Hgz.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  remember (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) as lft eqn:Hlft.
  destruct (ex_some regs m1 m X G E N C h l lft HDI HRG EG GC GA EX ltac:(lia) ltac:(lia) Hgz Hlft)
    as (R1 & Hms1 & HRG1 & A20 & A19 & Atr & Hfr1).
  unfold ex_some_pc in Hms1.
  destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  2: { rewrite (extra_loopm_stop _ h X (ds_pending X) lft ltac:(lia)).
       exists R1, m. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [exact Hms1|]. split; [exact HDI|]. split; [exact HRG1|].
       split; [repeat match goal with |- _ /\ _ => split end;
               first [exact A19 | exact A20 | reflexivity | exact HSI | exact EG | lia]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Atr Lt) as (B1 & B10 & B11 & B12 & B21).
  rewrite Hpbs in B12, B21, Lt.
  destruct (t1_go R1 m1 m X G E N C h l HDI HRG1 EG GC GA EX HSI HPL ltac:(lia) ltac:(lia) B1 B10 B11 B12 B21 A20)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SIt & Ept & EGt & Egt & Hfr2).
  rewrite extra_loopm_S, Hpbs, (proj2 (Z.ltb_lt _ _) Lt), (wrap32_small (PBL - ds_pending X)),
          (wrap32_small (lft - (PBL - ds_pending X))) by lia.
  cbv beta iota zeta.
  set (t := ex_trip h X (ds_pending X)) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (t1_fret R2 m1 M2 (flush_pending t) (PBL - ds_pending X) lft HDI2 HRG2 ltac:(regback) ltac:(regback)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R3 & Hms3 & HRG3 & Hz & Hfr3).
  unfold fret_pc in Hms3.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms3 |- *.
  2: { exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
       split; [exact HDI2|]. split; [exact HRG3|]. split; [exact I|].
       intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B19' & Blp & Bex).
  pose proof (SI_flush0 t _ SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms3, Blp, Bex.
  destruct (Z.ltb_spec PBL (lft - (PBL - ds_pending X))) as [Lt2|Ge2].
  - pose proof (Blp Lt2) as B20'.
    destruct (ex_loop (Datatypes.S (Z.to_nat lft)) R3 m1 M2 (flush_pending t) G E N C h l (lft - (PBL - ds_pending X))
                HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0 HPL ltac:(rewrite Kz, Egt; lia)
                ltac:(rewrite Kz, Egt; lia) Lt2 B20' B19' ltac:(lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hpost & Hfr4).
    exists R4, M4. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                           eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop _ h (flush_pending t) 0 (lft - (PBL - ds_pending X)) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    pose proof (Bex Ge2) as B20'.
    exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact B19' | exact B20' | exact Z0 | exact SIx | rewrite Kg; exact EGt | rewrite Kz, Egt; lia
                  | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== EXTRA_STATE whole, from its body + 0x870 ===== *)

(** EXTRA_STATE against [gzx_extra]: + 0xacc (NAME_STATE's body) or, with output still pending after a flush,
    + 0xf4c *)
Lemma extra_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  (gzh_extra h <> None -> 0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x864)) : word) m s6u_rom)
                    (mkst R (Defl6x_2.ret_pc (snd (gzx_extra h X)) ((waddr! (AddrU.f_deflate + 0xa9c)) : word)) M s6u_rom)
    /\ DI m1 M (fst (gzx_extra h X)) /\ HREGS R
    /\ (snd (gzx_extra h X) = false ->
        SI (fst (gzx_extra h X)) (ds_pending (fst (gzx_extra h X))) /\ ds_gzhead (fst (gzx_extra h X)) = G
        /\ ds_gzindex (fst (gzx_extra h X)) = match gzh_extra h with Some _ => 0 | None => ds_gzindex X end)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA HSI HPL Hgz.
  unfold gzx_extra. destruct (gzh_extra h) as [l|] eqn:EX.
  2: { destruct (ex_none regs m1 m X G E N C h HDI HRG EG GC GA EX) as (R & M & Hms & HDI' & HRG' & Hfr).
       exists R, M. cbn [fst snd Defl6x_2.ret_pc]. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; dsred; [exact EG | reflexivity]|].
       intros r0 Hr. frx Hfr. reflexivity. }
  pose proof (Hgz ltac:(discriminate)) as Hgz0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  cbv zeta. rewrite (wrap32_small (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)) by lia.
  destruct (ex_pre regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL Hgz0) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hpost & Hfr1).
  destruct (extra_loopm _ h X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  2: { exists R1, M1. cbn [fst snd Defl6x_2.ret_pc ex_res_pc ex_res_st] in Hms1, HDI1 |- *.
       split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|]. split; [intros Hc; discriminate Hc|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  cbn [ex_res_pc ex_res_st ex_res_post] in Hms1, HDI1, Hpost.
  destruct Hpost as (B19 & B20 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0).
  destruct (fin_go R1 m1 M1 s1 beg1 lft1 G E N C h l HDI1 HRG1 B19 B20 EG1 GC GA EX SI1 Ep HPL Hg1 Hgl Hpl Hl0)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SI2 & EG2 & Eg2 & Hfr2).
  exists R2, M2. cbn [fst snd Defl6x_2.ret_pc].
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  split; [intros _; split; [exact SI2|]; split; [exact EG2 | exact Eg2]|].
  intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
