                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_1 DeflSlow6u_2 DeflSlow6u_3 DeflSlow6u_4 DeflSlow6u_5 DeflSlow6u_6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6u_7 () := KReplay.lz_vm "#$wjC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tLD!ua>1Z!uZ/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC:!sjT4D17b3D6U9DeflKit6u7DI_init!st_<DeflBlkApi6u=DSLOW_FRAME6u!s}l:!s}'!sza!uo,2DI!yw83and00!wgY7BitsLib2BR!ts_6Segs6u8s6u_segs!ugjFdC56Stdlib6ZArith6BinInt1Z3mul!t4V8ZlibSpec6zmodel!wx$ateState>ds_lit_bufsize!u;jRZ!tvs9ds_window!t$s7ds_prev!s~whead!s~wstrmI!#5Q>0!wFx_!y9Z!t$@<ds_hash!t'$!#9D9x!#9^39Datatypes6option00I!#9fT6CatSim6msteps!#:Qamkst!#3We7s6u_romC<!#7;aSlow6u_73FXG4Walk3FRM!#89c!s|&13LOC!ssl5HREGS!xQ<4bool!#8=Z9!#<~$Tac6reg_inK!t5<list!#>t3!sF31K!tuA2!tuY6MemRel9!s7$_out!v+=prod00K!sFA1!#9=<sub!#<$`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#4Me9TreeM!s0$tree_len!toc9dsl_pendA!y4`6mapped!t[b8dsl_SIZE!snb=p!uI$ing_bufC!#C-7notK!#7`B!|@a5cell!wfc8p!#?D%!t{<3na!~z?!sE$1!z;f6ZIface7arr_len!sxrge!}lc6p!#Ad$!sldhea!{/[Z!#3H&z!#3Hk6p_strm!t_b9zsl_inpu!#Nhl:zsl_outA!#Mij6RZmisc!ssi3CST!ual5rod!u\k3GDo!#4@75proj1!t3_:TreesRod6uAtrees_rod_clear!#SQm;got6u!s}%!u?=2!~~m3arr!#IRr8cs!{u&!#?s;ad!#RO<6of_natC!#97;length!u+s:cs_out_!#O{u<cs_avai!~1$!un<2le!#]o?1!y#86eq_ind!|Ni<region_facts!x+=pow!u<>t!#6Ma6zp!#E>]!sl'5zp_in!skZ!~J'@!#BX$!~I$apart!#3Hi3!#^ia!sq-9trod_ok6u!wY34Znat5Nat2Z9is_nonneg!w~<>pow_po!sN'!#TA7!#ds$0!sj<:pow!sf&!#e[72eq01!#LP;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vu$!#VD=!#OB$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Tt=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#V<A1!sxA=!sx0C!zN<4find!vDE!vgF7!#_y8or!#Z-Z!#6Q'5tr_lo!skfhi!skb8tr_sdesc!snV3D6S@!#]b'_1_free6wf_lbs!#3T?3!sD@!|;F5!t|e2!t|$4hide!ssk6hidd!#QnW!#?l59dsh_flush!svi8!#=\%i!|H6;ZifyClasses;rew_iff_rev!#BJ2Peano2lt!siB5mkrelI!#V-?0!#=?=6inj_lt!#5gH5!#GI;3fs!#Gf,5Lists7ListDef3nth!xe_!#Kq%!xe$3ZRF!tS=snd!#|^@;bv_unsigned!#MYk6zrh_S8!#J}<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_O!tnqHD2!ugrV2!ugqI!zEqHD!svqPV!ueqW!#vi^9u64_rang!$$>i8apart_ij!#7z59SatDivModCZ_mod!#LD%!#M[&!#?_W:FillWinMem5!#P[$!#7+i:zr_!#Tg$sK!#8C96Forall02I!u1X6!#vL$8sideco!$0S\!sn+c_deno!#U:Y!#x&+3mkE!#9v<app!t/c6NoVa!#m~W!#DP73dfF!z{V!#\K??ds_dyn_ltree_fc!t-{d!t-'!wzcF0'K!zDi1K!$AY?5Instr;branch_!sX&!}qY!$=4+4e!#Pw$!sni!u8U!tHk;!#RiE7!#E^H1!#P;75False!#30Z!$AF-ed!#5,B1!#4=_9scs!#4>h=!t^%_of_rev!#^B73and!#fI98!#fI$_rC3!#G\$7tactics<f_equal_help!#P1D4!y9j3!v,c7pins_okI!t^i!yafvv!uJc8vb_goal!$,If;LmatchModel8wb!#@k[!s~@p!s~'!v[c3vf1!v\df!v\'!yqcrg!so$!#@^_6!#Al$00K!slg!#43`7flat_ok!sk`6sok_ok!$V8:?!s<2>Riscv!sE+8store!tR\!wc,>symex_!su'I!#YB8e!#XXEe!#YfA7!#ZQ%!sMB9and_morph!#6w8!#[;$fl!smB6mkapp2!sLB3in!#Jq68ZifyInst7Inj_Z_Z!#\9Dapp!#Wm<to_na!#:Pc8!|V&!}Gd;!xb&oun!#Zjd!$Ch&4dsCu!}S`9sym_state!#D&k8!#}<?3!#4@`sentry!#4@b!sl&1I!vYj!#OU`3run!yud!uH$!t]%!$Qz=N00!#bQ@5bv_eq!#7P`regs!#7Pd_reg!#;Mdchang!$CbZ!sn-sr_pi!$F/Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#J/^!v-+_log!#^1U7CatExec6wbytes!#=eJ6BvBase=Z_to_le_!sc%!#^jg9DI_st_top!uE^D!$6w$_!tn0!$+W9x!#B,[!$IV$4cell!sh`@cell_write_other!#d9kB!t$-same_at!#T;E6!#>I;4lxor!#P`;tra!~6b6s!$Iy]!#3j+:!$Y?$_!$VG[!w_'!s7$_out_!|-&!st_>!st,ref!yIbsub_franges_here".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSLOW_FRAME6u DSLOW_FR6u.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSLOW_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).

Let HL : ZRH6u DSLOW_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflSlow6u_1.HREGS_via S flush sp).
Local Abbreviation LOC := (DeflSlow6u_1.LOC sp).
Local Abbreviation LOC_DI := (DeflSlow6u_1.LOC_DI ROM mem S p zp ds flush ra sp HH).
Local Abbreviation avail0_st := DeflSlow6_3_free.avail0_st.
Local Abbreviation avail0_blk := (DeflSlow6u_1.avail0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation head_pc := DeflSlow6u_1.head_pc.
Local Abbreviation head_blk := (DeflSlow6u_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_pc := (DeflSlow6u_1.fillr_pc flush).
Local Abbreviation fillr_blk := (DeflSlow6u_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret0_blk := (DeflSlow6u_1.ret0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ltail_st := DeflSlow6_2_free.ltail_st.
Local Abbreviation ltail_blk := (DeflSlow6u_1.ltail_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation avail_pc := DeflSlow6_6_free.avail_pc.
Local Abbreviation avo_blk := (DeflSlow6u_1.avo_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ins_str := DeflSlow6_2_free.ins_str.
Local Abbreviation prev_st := DeflSlow6_2_free.prev_st.
Local Abbreviation PLR := DeflSlow6_2_free.PLR.
Local Abbreviation lm_filter := DeflSlow6_3_free.lm_filter.
Local Abbreviation dec_cond := DeflSlow6_3_free.dec_cond.
Local Abbreviation ins_blk := (DeflSlow6u_2.ins_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation nil_blk := (DeflSlow6u_2.nil_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation setup_pc := (DeflSlow6u_2.setup_pc ds).
Local Abbreviation setup_blk := (DeflSlow6u_2.setup_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lmret_pc := DeflSlow6u_2.lmret_pc.
Local Abbreviation lmret_blk := (DeflSlow6u_2.lmret_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lm2_blk := (DeflSlow6u_2.lm2_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dec_pc := DeflSlow6u_2.dec_pc.
Local Abbreviation dec_blk := (DeflSlow6u_2.dec_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation mavail_pc := DeflSlow6u_2.mavail_pc.
Local Abbreviation mavail_blk := (DeflSlow6u_2.mavail_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_blk_near := (DeflSlow6u_3.dist_blk_near ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_blk_far := (DeflSlow6u_4.dist_blk_far ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_blk := (DeflSlow6u_4.dist_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation insl_pc := DeflSlow6u_5.insl_pc.
Local Abbreviation insl_blk := (DeflSlow6u_5.insl_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation exit_pc := DeflSlow6u_5.exit_pc.
Local Abbreviation exit_blk := (DeflSlow6u_5.exit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbm_a := (DeflSlow6u_5.fbm_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbl_a := (DeflSlow6u_5.fbl_a ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fb_b := (DeflSlow6u_5.fb_b ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbm_e := (DeflSlow6u_5.fbm_e ROM mem S p zp ds flush ra sp HH).
Local Abbreviation slit_pc := DeflSlow6u_6.slit_pc.
Local Abbreviation slit_blk := (DeflSlow6u_6.slit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation break1a_blk := (DeflSlow6u_6.break1a_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation break1b_blk := (DeflSlow6u_6.break1b_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation break2_pc := (DeflSlow6u_6.break2_pc flush).
Local Abbreviation break2_blk := (DeflSlow6u_6.break2_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fina_pc := DeflSlow6u_6.fina_pc.
Local Abbreviation fina_blk := (DeflSlow6u_6.fina_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation b84_blk := (DeflSlow6u_6.b84_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbte_blk := (DeflSlow6u_6.fbte_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fine_blk := (DeflSlow6u_6.fine_blk ROM mem S p zp ds flush ra sp HH).
Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

(* [comment removed for export] *)
Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

(* [comment removed for export] *)
Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
(* [comment removed for export] *)
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSLOW_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSLOW_FRAME6u, DSLOW_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P19 := fresh "P19" in let P20 := fresh "P20" in
  let P27 := fresh "P27" in let P21 := fresh "P21" in let P18 := fresh "P18" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P24 := fresh "P24" in
  pose proof HRG as (P8 & P2 & P9 & P19 & P20 & P27 & P21 & P18 & P22 & P23 & P25 & P26 & P24).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].


(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSLOW_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + 120) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + 112) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + 104) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + 96) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + 88) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6u_segs m (SP + 80) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6u_segs m (SP + 72) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6u_segs m (SP + 64) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6u_segs m (SP + 56) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs0 27)).

Lemma FRM_keep : forall m1 m X regs0, DI m1 m X -> FRM m1 regs0 -> FRM m regs0.
Proof.
  intros m1 m X regs0 HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27). unfold FRM.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSLOW_FRAME6u in Hsp.
  repeat split; (eapply (top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DSLOW_FR6u; lia | unfold DSLOW_FR6u; cbn; lia]).
Qed.

(* [comment removed for export] *)
Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DSLOW_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

Lemma pro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_slow) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0xb8)) : word) M s6u_rom)
    /\ DI M M ds /\ FRM M regs /\ LOC M
    /\ HREGS R
    /\ (forall r : reg, reg_in r [2; 8; 9; 10; 11; 12; 13; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 128, 128)] mem M.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6u_7 ()) [] "#<>~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004gS1AQ!t8$5JS1B!s~$!tK$CO1S1Dg005hS1Eg006DS1FQ15Q1DO2dO3O2g006gS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g007kp,3ROMp,3memp,1Sp,1pp,2zpp,2ds!tx'!sX$!tB$g0099S1Lg00:PS1Mp,2HHO<g00;dS1N!suC2spQ1LQ1!sI+!s+%2dsO<S1Of0Q1Og00<mS1Pg00=Hg00>IS1Q!v5'!s%+1!y:71!s/11!ve+RO1S1SO1S1TO1S1UO1!s$'S1VO1S1W!s8,!s<%X!t@71Q!sO5Y!ti:1Q1V!sR1O1S1Zg00?U!v9=O6S1[!v^1g00@^S1\g00A;S1]!vM%1!tE$!{t$^O2S1_!vj/;S1`Q!v`$BZ!wYXg00CcS1a!t:&g00E=S1b!s5,FUS1c!s5,GmS1d!s5&O?S1eQ1PQ1?g00IES1fg00IcS1g!u1+!s0'O3S1h!sR%Q!sM$K=S1i!sM+i!sM-j!sJ%Q!uw-]!sE-kO2S1lO2S1mO2S1ng00LZS1oQ1>!s%$o!~k%M4S1pQ!#3k%8!wZ%qO1S1rpB1000S1sQ1s!vZ%MVS1tQ1Qg00NYS1up,2fxf9!|v$<!xd4!xj2!zI/9!xp/v!y'3O1S1wQ1EO3S1x!wE+OZS1yO5Q!tE'1!tE71!s%1!t%8z!t%&{f0Q1yO5S1|O3!w9$!}dMf0f0!}\+}!v<%PeS1~f0f9O2!s7%R;S20!s[$f0O2S21!s=%SHS22!t+%!#3S'spf1O4S2!tV%6Q15O1S24!yH%TWS25g00U7S26f0g00V>S27Q24!#58&J!uI%28Q!s=0B!x@$S29!sE&:!sE41!|@%2;O1S2<!sM&=!sM1D!s=&>!s=1I!s=&?!s{42Q1RO1S2@O1!sJ$!sG4S!s?;2Q!tX%AO1S2B!t/&C!u+6!sM%DO1S2E!sM&F!tV7CO1S2GO1S2H!sM&I!uz7C!y0$2!ve'K!sq7HO1S2LO1S2M!sM&N!sq7!sM$OO1S2P!sM&Q!u]7@O1S2!vD$S!sM&T!u]7@!tg%U!sJ&V!sJ4TO1S2W!sE&X!t_7S!si%Y!sJ&Zg00V^S2[Q24O1O3!s$CS2\O2g00W>S2]O3S2^!#<P,f1O2S2_Q1@f;f1O2O3!#3;$i201rpB1120g00W^S2`Q27g00XeS2aQ1fQ1fO2S2bg00YES2c!s9%g00YeS2d!|w&!w>%!xX$eO1S2!sY$gQ2fO4Q2[Q2bO1S2hO3S2i!}i%f0O3S2jO2!s$,i211MpB0121O2i221R!s3$2O2f0Q1`Q1n!}$$eQ1mQ!#5r/!#5L%Q1tQ1Q!#3{'=Q!#4@&Q!#4;$!#3A&}!s+$~f0f=!~]$Q!~L$Q!~/%24Q!vU+!vL%?!vL/!vG%Q!u/1!u&'!t}/!tt%PQ1hQ1l!t}GA!t}EA!t}GC!t}X!tt%PQ1jQ1k!t}GE!t}EE!t}GG!t}XjQ1kg00ZB!ta$XQ1YQ1ZQ!#?c2Q!#??/f=O<!#7|$[G!s]/!#993dsO8S2k!sR%\RQ1Q!sI/2dsO4S2l!sE%]\S2m!#=j'Pg00_3!sW/p!sW+!z{$2`!ts-3memO3S2o!s_%`<S2p!t8,g00a@O3S2q!s_$p!#<K'bHS2rp,1pO1Q1_O3S2s!#>]$cUS2t!v{$r!|r+1g00cnS2uQ1qO1S2vO3O1Q!sM21O1Q!s@%S2w!~t'31x!wU$3S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!xU&kQ2~!yPGJ!yPEJ!yPGL!yPW!tt&PQ2lQ2}!t}GN!t}EN!t}GP!t}X!tt%PQ!y{,2|!u+GR!u+ER!u+GT!u+X!t{0PQ2nQ2{!u+GV!u+EV!u+GX!u+X!tt%PQ2oQ2z!t}GZ!t}EZ!t}G\!t}X!tt%PQ2qQ2y!t}G^!t}E^!t}G`!t}X!tt%PQ2sQ2x!t}Gb!t}Eb!t}Gd!t}XsQ2!zN$e!#7C$dPS30!#8#'g00eSS31!#7+&!#WK$g00f[S32g00g:S3!s8%gYS34Q1fQ!#QF'O2S35g00hkS36!s@47O7S38Q1PQ!t>1j=S39!t>'JQ32!s%$!#Ux$3:Q!t2&b!sp-;Q!t,&!s;/<O7S3=!t,5kCS3>!t,-!sx+c!sc-?!sx'!s;/@O7S3A!vD%lI!sz/mTS3B!sz%!#NW%1SQ!#Sp+6S3C!s]%nZ!#;y,2zp!sK-4S3D!sK%oc!sH93S3E!sH$117!#V,W!sr-<S3Fg012D!s7$!w_,!vb,!ur,!s]-5S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!{VGg!{VEg!{VGi!{VW38Q3M!y,$=Q3L!t}Gk!t}Ek!t}Gm!t}X!tt%PQ3AQ3K!t}Go!t}Eo!t}Gq!t}X!tt%PQ3CQ3J!t}Gs!t}Es!t}Gu!t}X!tt%PQ3DQ3I!t}Gw!t}Ew!t}Gy!t}X!tt%PQ3EQ3H!t}G{!t}E{!t}G}!t}X!tt%PQ3FQ3G!t}Fp+01@!u$D!sL$!u'Fp+01B!u-XF!#6e$3NS3N!tZ%O1Q1P!#6s-!s7$Q2`g014]!#7$?!#6=,8!#74-O3S3O!sk$!#L`%Q!#Vb'LO2Q1LO3S3PQ2xO2S3QO2S3RO2S3S!viMD!viHD!viJF!viT!sQ%f0Q!vd-3S!vg53R!uJMH!uJHH!uJJJ!uJ\!u951PQ3OQ3Q!uBML!uBHL!uBJN!wf^!u-$1PQ!z-$!u7MP!u7HP!u7JR!u7^!u-&g015gg016BS3T!wc'g017[S3U!s6'f>O3Q!sE090!s6-Q!sP-?O3!s5/2!v9$!#om%Q35Q1\Q1J!#p6,2S3VO3S3W!sL-;!#pV/3X!sA-?!#pJ/3Y!sA%g019Kg01:Y!#3A,1S3ZQ3ZO3S3[!sh+g01<2S3\g01<OS3]g01<oS3^!sA%=O!sf/O2S3_O1S3`g01>j!t%1aO2S3bQ3bO3S3c!#5T$@GS3dg01@cS3eQ!sI%fQ3dQ3`Q3`O2S3gO2S3hO2S3iO2S3jO2S3kO2S3l!yVJW!yVHW!yVJY!#8:WWQ3lQ1PQ3XQ3k!u-J[!u-H[!u-J]!u-X!t}%PQ3YQ3j!u-J_!u-H_!u-Ja!u-X!t}%PQ3[Q3i!u-Jc!u-Hc!u-Je!u-X!t}%PQ3cQ3h!u-Jg!u-Hg!u-J!#L]X!t}%PQ3fQ3g!u-Jk!u-Hk!u-J!#LfXfQ3gg01AAS3m!#6l&f!#Tz-Q!#W<2!#U~&f0Q37O7i241z!sx$4ftQ3VfEO6!sfHQ3V!sg$Q!tG&;!tG4!#WE-:f0Q3<O7!t8&q!#8<+fB!t?3!s^0!sO,!sf$!t<'?!t<4>!t<3@!t<+n!#97+f?!t<3!#X40!$'6+3@O7g01A]!$2tR!#VP&2HHO<!xx$PQ3dQ1L!$4V$2Q3!#F?$g01C0S3nQ1J!#x>&!s%/!#Zi%oO1S3pO1S3qO1S3rO1S3sO2S3tO2S3uO2S3v!t3,3ep,1SO2S3w!s5$\!#YZ$!$1J:2Q2OO1S3x!$&H33yO2S3zQ!t5%{O2S3|!t5%g01CMS3}Q3e!y2+O2S3~!t?%!yF,3VO2S40!si$O2S41!tu/!xT+O2S42!sa'9!sa03!sa+4!sa1>!sa,5!sa'!x5+!#?R$!#>o'!sf$6!sp+7!sp0!#pF&O2S48!sp&!#pZ-2S49!uy%4:O2S4;!tV1B!sd,<!tV'B!|<-!w:-!x6$4=!vz$4>!s,%?O2S4@!ti+A!t'/g01CiS4B!z#$O1O!vA'!s8+Q3bO2!sb+C!s_/DoS4D!s_-}!s_$!s8'!#`W%3ZO2S4E!sj-FO2S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4M!#4z$3vQ4M!#5{H23!#5{F23!#5{H25!#5{W!t}%PQ3|Q4L!u-J7!u-H7!u-J9!u-X!t}%PQ41Q4K!u-J;!u-H;!u-J=!u-W!t}&PQ44Q4J!u-J?!u-H?!u-JA!u-X!t}%PQ47Q4I!u-JC!u-HC!u-JE!u-X!t}%PQ4;Q4H!u-JG!u-HG!u-JI!u-X!t}%PQ4AQ4!#SSI2K!u-HK!u-JM!u-X!t}%PQ4CQ4F!u-JO!u-HO!u-JQ!u-XCQ4Fg01F4S4Ng01GDS4O!$-L/Q3yg01HOS4Pfnp+01bg01I`Q3_O1S4Q!#;>&`O2S4Rg01JES4SQ1JQ3sO2S4TQ!#>U$1JO2S4U!sU's!#9{%eQ3tO!#W4%S4V!s/'W!sN&!s\%Xg01JmS4Yg01KIS4Z!t,%f1O3pB0000i252Ha!uM$5S4[Q4XQ4Y!t9'!t-+!v2$5S4\f1g01KmS4]g01LGg01Lm!t<'O2Q4UeS4^O1S4_Q4Vp-0Q1fQ2[g01MNS4`O1g01N:S4aQ!s3'ZS4bQ1ff1O2S4cg01O8S4dQ1f!sE$OVS4eg01P:S4f!s;'PeS4gg01QDS4hQ4hg01QdS4ig01RDS4jQ!sQ&Q4gQ!sG$Q!sB%hS4k!sB:SLS4l!#Wg$T7S4!#G;$eO2S4ng01TZS4og01UAS4pQ1fQ13O2S4qO4g01UdS4rO7S4sg01VDS4t!t27f3O6S4uO7Q2uQ4hO1Q4sO8g01Vh!sU,iO2S4vg01WJf0f2Q4]Q25g01X<S4wO2S4xQ1?!s9&\f0f!w8$wO3dg01YH!u&%f1O3O4S4yi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xx$9i2:4__p!s4%:S4z!x9&!#AM&f0O2f!#A}&ef1!y>09!s+$:S4{f0Q3{p,1SfNO3i2;7__arith!tA$;i2<7__sat13!s7$<i2=!s7&2!s7$=!s='>4cstr!s4$>Q4QQ4RQ4TQ4WQ4[Q4\Q!|C%1B!$@p$4|O2S4}Q!|@+4|!|@,nQ1J!s7$S4~!|K+50!s/'1!{f&!|6%4|!|6,!|0&52!|00!sk,!|0&53Q4_Q50f4Q!{n$54!{n/!{\$Q!{d&Q4cQ!{P&Q4e!yK7Q!{29Q4uQ!{09Q!{''YgS55Q1fQ4qQ!{4&yO2O3S56Q!{1$ZJS57!sG$!sD$1JO2S58Q10Q3rO1O3S59O4Q4rO7O7S5:!zt,!tF>Q!t'$Q!s~%58Q1<O3S5;!sn'8Q4vQ4y!zN%!zB%!z9%!z1%!z%%!y~+f1!#Hq$f0!u1$!#G}&5!#J8%f1!s=%!wG2!z9&f0Q3w!z6$QO3!z''?!yr&5!s7$?!yr%!y~1@!sI&4!s7$@!sO->O:!#Nk$ZmS5=!tR$zg01[GS5>Q4OO1O2Q!s>$g01\LS5?!s;$!#PL$!sT$y!#3V$5@O2!sQ'!si%]QS5A!si0Q3\Q!s9&!#Lf+2RO1S5BO1O1S5CO2S5D!t+&!sy%O2Q4NQ!#9w,!#N8-Q4Pfo!#_r$!|L6_Q4VQ4zQ!}f$4:!s_+f?!v['!vJ5!v3%g01^Y!#Tf%3HWF!#L>%d!#X''!$Y=+!}8$!$YV+!#TV+9O1S5EO2S5F!u<%!to5}Q51Q52Q53!~I&5EO2!~>,!s4$!~>%5F!~3,G!s/%!~005E!~03!~,0!se,!~,%!~&$GQ54Q50f7!~0&H!~0,!~35g01_h!|f$bQ1ff2O2f1g01`FS5I!|E$O4S5J!~V[!#9Q84O6!}NB!~i&g01`d!s1$!#:d$!$g1%2S5K!~f'^O2S5LO3O3S5M!~+$!~f,!~cJ!s]%!~UKi2A4__x!#B7$A!~c1!~f$2!~f+1\f1!tp$!~m+!~j+1\f2!sA'!~q8A!~w+48!zE-!{Q+FO4!#3-&B!~c&!tu%B!~c-!{h5!#3%%i2C!s[&!uX%C!sa->i2D1H!s1$DO:Q1P!~C&49Q!#3A1Q!#3<%!#Y>,!|Z$_!#3A%N!#3A,49Q!#3<25D!s_/!sT%O2g01aGS5O!tG,3z!#3\&!#^^-!#]a-!s%'2D!#]_2!#]i,5P!tH+!#^O;1!s50!su%S5Q!sx;R!#5$/!t}-X!#5q-1XQ!#5W$S!#5W1S5Tf1!uh$bTS5UQ5TO1Q!up/49Q!u+-5R!vN5!sO,!tB-5S!vw7S5Vf!s6$UQ5V!~W$cc!#cbc3dQ3e!$qz'2S5WQ3d!s6'!w-$4O1S5XO2S5YO2p+02H!$A;$!$8q&!#MTGY!#MTGY!#MTI[!#Z+W!$:pRp+02]!u-H]!u-J_!u-X!$:yRp+02a!u-Ha!u-Jc!u-X!$;&Rp+02e!u-He!u-Jg!u-X!$;3Rp+02i!u-Hi!u-Jk!u-X!$;<Rp+02m!u-Hm!u-Jo!u-X!$;EU31!u-G31!u-I33!u-XF!u'$!$7Z/!u6L5!u6H5!u6J7!u6T!sQ%f!$9jn39!uJH9!uJJ;!uJ\!$9je3=!uBH=!uBJ?!wf^!$9jX3A!u7HA!u7JC!u7^!$9j+e3S5Z!#@@]Q3:g01fBS5[g01fmS5\Q3:!$XI&!s%/:O1S5]O1S5^O1S5_O1S5`O1S5aO1S5b!#P&%JQ29O2S5cg01gES5dg01gjS5eQ1fQ5\Q3]Q3}g01hIS5fQ3:Q1JQ4]!#Wd&Q5bQ29!s7&!so%gO<!#RM;!#Z&2!#N\%!#NW+!#LQ?8g01hkS5h!#MM%!t>%i!#La%!#L_:Q5cf0!#K+$!#Jm9>O4O>!$mc,1iRS5j!#Lz$g01ioS5kQ2b!w@%jKQ1L!wz%2sp!x#1O6S5lQ!$x[&Q3eQ3eO4S5mO4S5nO3g01kWS5o!sF&5nO3O3Q1!$\h$d!$#['g01l4S5pQ1<f0O2S5q!wr%5qQ40O2O2S5rf4f1f2f1!sG%sO2i2E2Hx!z8$E!s+$!t#$5rQ2w!zj$E!s+$3Q!z;a5]Q5[Q5\!s/$!yY'B!$'q,5t!w]&uQ5dQ!y\1Q5f!s^$t!yF&5t!yW+!yL}!yA%!t9%hQ!yDFu!yDPQ!y?'Q!y:%5]Q5lQ!x`%vO3Q!x[,v!x[2!$+U&!xL/3!xL%wf6f1Q5s!#3P%!x>/w!x>r^!x>'^!x>,^!x1&x!x1:^Q1^!~b'^!x1~!x1'5L!x%Jx!x%a^!x%,y!x%0y!x%2>!x%66!x%%zf8!x%;z!x%r`!x%'`!}A0RO1S5{!x1&|!x1:`Q5{!}<'{!}<~!}<2{O2S5}!x<J|!x<a`!x<,~!x<0~!x<2B!x<6@!x<$60f:!x<:60!x<2g01l^Q1L!x;/!#8o3p,2HLO8Q1!$NP%mnS61p,1S!wu%62Q3eO3g01nN!sqK3}!$;6'g01o^!s^P!$7d,g0211!u6PQ61!v[,!u6%3!u6&22D!tVQ!#[0+g023U!scQ!$8o,g024d!u<U!$A5+O2S64!u<'65!sqU9!sq05!sq'7F!sqK5=!uM'!$:],!t-%4E!su$!u]$8!vCMdQ1J!$>n,g029e!scR9!sc-;!v4L3~g02<DS66!#Gi%VQ1KO2S67!$dA$!#lm%pQ1<Q67O2S68!}9%68Q4~O2O2Q!sa+W!%=k%29!%Q~+29!%R^%S69!sx6!zQ$:!sx&:!sx4X!sx'<!sx-<!sx+;!sx6;O2S6<!sx&<!sx4Y!sx'B!sx-B!sx+=!sx6=O2S6>!sx&>!sx4Z!sx'E!sx-E!sx+?!sx6?O2S6@!sx&@!sx4[!sx'H!sx-H!sx+A!sx6AO2S6B!sx&B!sx4\!sx'!%W@,2!%W@&S6C!sx6CO2S6D!sx&D!sx4]!sx'M!sx-M!sx+E!sx6EO2S6F!sx&F!sx4^!sx'P!sx-P!sx+G!sx6GO2S6H!sx&H!sx4_!sx'S!sx-S!sx+I!sx6IO2S6J!sx&J!sx4`!sx'U!sx-U!sx+K!sx6!|[$L!sx&L!sx4a!sx'W!sx-W!sx+M!sx6MO2S6N!sx&N!sx4b!sx'Y!sx-Y!sx+O!sx6OO2S6P!sx&P!sx&g02=J!#Rd_3!$T1'!#A<$!s7,!t9%3e!#{U&O2S6Q!#A>833Q3e!#A>%3eO!%+m'!#|8'!#Fd%!so,R!#AX&g02>YS6S!#=T,TQ!$Q#%e!s7&!#{q&6!#Ub'!s+%S6V!#|Y;6S!#:,2WQ45Q4X!sr'4!sr3X!sZ$!#9n0YQ42!sZ-5!sZ3Z!sZ$!#=S0[Q4<Q!u&,3!sZ3\!#}$$Q5H!#D=dnQ!#Tt'!v{-]!#DBB6Q!#DB&i2F!#xJ$3!#y8$Fi2G!s7&!$44$Gi2H!s7%28!s7$Hi2I!s7&9!s7$Ii2J!sY&!s{%Ji2K!s7&1!s7$K!sp'L!s=&!$&w$L!t@'M!s=&!$-Z$M!#El&!zP'!$[i&2Q5bO1S6^O!#Hs'3O1Q2<O2S6_!zX:!zG26RQ6^Q2<!#Ya&<O2!#Hz'6TQ!yg?WQ6XQ6YQ6ZQ6[Q!x5o6]!x5,!t`$!x,C_!#II/F!v}%!wd%!wY%!wN%!wC/!w8/!w,1O@g02?J!#If%33g02@Q!#Z;?6`Q5mO4!sX'!w%&!s<&O2g02AdS6ag02BES6bg02CMS6c!%6},2DSS6dp+03dg02EW!up$7Q1f!~e%7!s6$g!s9'!#y7%2[!v_$!%VM%6eg02F4S6fO3S6gg02G;S6h!%5n-!%du+2HGS6i!s5,IgS6j!s5&O4S6kg02KGS6lO4S6mO3S6ng02LKS6oQ2]g02MSg02NES6p!#aY6!s%U6^O1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79g02OMS7:Q3e!ur$7;Q27Q6bQ!ua'PUg02QGQ5tQ79O2S7<Q!sT-=Q2[Q6bO1O3S7>!|Hf!$>YX!#5lEq!|U'!$1o%g02RO!stVqg02S3S7?Q4n!$25&6!$27BQ1f!#<+$f0!#K=&f1!#L3&SZ!#8`-pB1129f0p,1SfTO2!~8k!%SO&fg02T7S7@Q6m!x@$Q!s1&!xC&2S7AO3O1eQ!}Y-!sG$;O4eQ6a!y3$nQ!xi,fI!#M_%!so&<O2Q7AO3!sh5=O4eg02U;!sj%O2O6O6g02U\S7B!sQ0!zB%7;Q7>O3O4S7CeQ7Cg02Vc!sb$!t#/dp+03eQ6gQ6kQ!}j$7D!%g'$6b!tu$!sr'!zi+O3S7Ef0O4Q!tE/7DQ7EO4S7FeQ7Fg02X1S7G!#nn%!#C/$fQ2>O2S7HQ!%z>-P!sJ3?O2S7I!%yx1S7J!sQ68O2S7KQ1GQ3\Q!%bd$2S7LO1S7MO3S7NQ4YO2S7OO2!u]%7GQ7JQ7Op+03d!s4$NQ4Yg02XLS7P!t&$!%zT&!s3$?Q1=f0Q7MO3i2N1b!zO$Ng02X!#Zx$=Q1G!sY'Q7L!#Bz&=!zL%Q1G!$?m'!~5~!}$AQ7?!$=M$g02YGS7QQ!$IC-!vP%RO3S7SQ!s-%T!#;yA!}K,!}A%0!wC$df0!ss&U!s-&VO3!}E,!vq$!}Dl!tG$!w;'O3eO8Q7Kp+03cO6Q1EO4O4O4!yF,!z0$!|o$!{T$f!{T0W!}~$!zJ1!z=$Q7@Q7WQ!#:D'!#8B$XO1S7YO1S7Z!s\4K!s\+g02YjS7[Q6pQ!sY%\Q7:Q2f!#3&$]!sa&4YO2O2O2S7^eQ7^eg02[2Q7W!{E&7Q2a!x#%\:S7_O2S7`!#r%%7_Q1DQ79O4Q27Q!s=0IQ7Z!s=6JQ7]!%kj$7`!#>7'7aO3S7beQ7bQ7GQ1PQ3wQ3}p!$tK6!s%~!s%c2eO1S7c!$><%7d!$>I,7e!$>`6!s$mS7fO1S7gO2S7h!#}L$!#P|'2!s<$iQ3}Q2gQ!sJ%jO2S7k!sM&5W!w3$!#Br%5{O2S7lO2S7m!#4g%nO2Q7GQ3wQ7h!#3Oe!$NY&!$YA$p+01m!$NW/!}La!tnd!$X+[!$VUJ4q!#J;+!wU%o!$VRV5<Q3}f1!si$!#?^-!s+$!$V1+!v~rO4Q7GQ7kQ7n!s/$iQ7j!w:~!w:C!$Ph:!#q%D!$I[4!$|n$!|a,pO2S7qQ4o!#EP+S7rQ4uO7S7s!xZJnQ4oQ7S!$[{XQ3dQ7!&+Q$7tf1O2S7u!~4'df1!#;%%v!xn;u!#OS$+021!|o~!|o~!|o2!$auXQ4q!$UO/S7wO7S7x!x/I7SQ5hQ!}XY!$a+%f!%-c$S7yO2S7zQ3}Q7v!}m>dQ7p!#@:$2S7{!x2w!}{&mQ4YQ7GQ5WQ7l!#8#m5Y!#c%'+01O!z:~!z:~!z:o!#}{%X!#[O'!$\kJ!#8y$5}!z<a!tG$2!#8|$5{!z5:5W!w{zO4!#G30!#?~%g02]BS7|!#G5%g!#G5/}Q78O2S7~!#aO$7~!|=$!#@g17|Q7}Q7XO2S80!sO%80!sO>YO2S8!#i{%8!v$%O2!#F|+82eQ82eg02^FQ7}!#Fw%5eQ1fO2S83Q2c!#bm%78Q7gO4S84Q27Q!s@0X!s@&5!s@4YQ5{O4S86Q2[Q83O1S87!#F~%88O2S89eQ89Q7G!#8I+3eQ!#^=8Q!#^8'Q!#^3'Q33f0O6S8!#w~%8:Q1BQ7cO1S8;!uW%<!$0,%1P!t2\!%Cc&O6S8=!t7&=!t7$eO1S8>!t7%?!t7%S8@!t:_:!t5%A!t5&AQ!t,'B!t,'C!t,^5]!t,%!#vk%8D!t,+!$-6%S8F!#F~$8GO2S8HO2!#Lt$_O!t2,f0O2Q8<e!$-}%7GQ8@Q8H!sO%`gS8I!tT,!sR%?!sR/CQ8!x]$8I!tq,!sM%B!sM/FQ4Y!sM'j!sM0E!sM'!|p'!|r&f!|u/b?S8J!|u&i!|u/8K!yK%3S8!#v%%8LQ!yC%!y@98JQ8K!xs-3S8M!s_&M!v]&!s_@:!sZ%!#vD%8N!sZF!wm$3S8O!sZ&O!sZ1!}t'O2S8PeQ8Peg02cD!ud&h!ud-!}G333Q8;!s=6!#ir%8>!sB6:!s=85]!s=%!~-'O3O2S8QeQ8QQ7Gg02dMS8!&7>+Q8KQ2cg02eUS8SQ25g02f[S8TQ7\Q29Q2fO3S8UQ2]O4S8VO4S8WQ1PQ!si4Q!sd$Q!s_%!#FM-3p!#FC'8X!sv&YQ4wO4S8ZO4S8[!svE4?Q8XO3S8\!s_&!t\$^!tWLU!tM%_Q4?O3S8`!sl&aO4S8b!slE5CQ8_O3S8c!s_&dO4S8e!u~N2L!uy'fQ5CO3S8g!sq&hO4S8i!sqOGO1S8j!st%kQ8!vo$l!st&mO4S8n!stOA!tg'oQ8kO3S8p!sq&qO4S8r!wbF|Q8oO3S8s!s_&tO4S8u!tRH4>O1S8vQ4|O3S8w!sg&xO4S8y!sgH5BO1S8zQ8vO3S8{!sg&|O4S8}!sgH8jO1S8~Q8zO3S90!sg%91O4S92!veI:O1S93Q8~O3S94!sg&5O4S96!sgE2SQ93O3S97!s_&8O4S99!zQFEQ2SO3S9:!s_&;O4S9<!t@F9Q5EO3S9=!s_&>O4S9?!#9S$9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9M!#Z<%dQ3e!#hP&9O2S9NO2S9OQ3dQ7!$/$$S9P!#Gh~!#GhA!#S9P!$}z$7SQ5iO3S9Q!#N{&9R!#G'HS9S!tx&!#S9'3\Q7v!v:&TO2S9U!#G/4S9V!#S@0!yA$W!#G2jS9X!wH~!wHD!#RRJT!%%%/S9Y!#K?O7z!w7$!w4%f!%$P%S9Z!#K=7!#R?,!w1$[!w1k!#A@$!xh,@Q8KQ7\O2S9\!xs&]O2S9^!t{&9\!t{/_O2eg02gaS9`Q8KQ8UO2eQ25p-0Q5o!~='VO3g02hfS9a!~_05j!sH-S9bO4Q!sm%9bO2n010!s#$20101eQ8WeQ7GQ8[Q9M!#iu&!~&-8XO2S9cO2Q9!%wj%3dQ!#=m$2S9dQ!%A8%2ijS9e!tT,1GQ9cO1S9fQ5bO4Q4wO3S9g!#rh~!#rh&!#SGO7rQ7wO7S9h!zZ,!#`bV!#3;0!#Sw$!vY%iO3S9j!{2+kQ9Y!#SPD!#E`%7tQ7yO2S9l!yc1v!t&&mO2S9nQ9Z!#S[0!#sr%!{;%2S9o!{;kQ7GQ9dQ9g!$4O~!$4OF9iQ4oQ7R!$4GB9d!$4Glg02jjS9p!{K,9cQ5b!#:q~!#:qL9k!#:6Jq!#:6+9n!#9x6rQ!#9gl!#9d~!#9di!}k%9j!#>$%s!%;uO!vs't!#9r29mQ29!%G7;S9uQ!#9alQ5[g02l9S9v!#PN'!$ao$!%D$+!#9h$w!$?z+9vQ3]Q3dg02lS!s]+!$?|,!$ap3!$?t~!$?tB4o!$b7E9w!$?lnS9x!$b&+9c!$a|-3\Q9cQ3]!$D,$9yO2S9zO2!%8O$Mf1g02m5S9{!sc-pQ1<f1O2S9|O2S9}Q3}Q9|Q9zO2S9!&aJ%!s<+!t-%29!#VX%:0g02m\S:1Q9}Q9~!sO31ff!%Gd$3Q29O1S:!s[$!$\<$nES:4Q9}O1Q5dQ1fQ!$8U$!sY-!s4$Q1fQ:4Q3}!$t#$O1i2O1y!sH$O!sN%S:5!u#$|!$1U%!u>$:6Q9zQ:3g02ncS:7!sp&!s%/3\!t;/!s19!sJ$Q1f!t%%g02oI!s7%g02olQ3\!td&4O2i2P1m!s]$Pi2Q1n!s1$QS:8Q9cQ9c!tk'cO2Q9yQ:2g030P!{Y&!t_&]Q3]!tW:5!$PB']f0O!$~/&3!{r-S:9OBO<O6f0O4Q:0!#@]h!#575!%K\\!#;~?j!|Y$K!|Y+!#5p?KQ5hQ9s!#mK5!tIV!$62'7qO3S::!tWT!#7O$::!sg$!tb+S:;!#7KGA!xp'P!#J<&U!#A{$:!}N$!#n\$3\Q:<!#6&$:=O2!#Fn'2df1Q7pO2S:>f!#o2%2!sT$>!s=$!}]%?!#873Af0!~Y&>O2p,2spf<O3S:@!#4Uji2R3Hx!#5L$RO!$o3/O8!#oY2!#K,%!ul%AO2Q9!&7L%!#I=&Q!#I81:AO1g0315S:BQ2dQ2!#FR$O1!#IG%O2O2eQ!#KC18YO4!#Kq4ZO3Q!#Kl;ZO3S:C!#Kl':C!#Kl5[!#Kl$^Q9L!#Kl54?O2S:D!#;:$9c!$]u&!sL%!#b&$2S:E!u]:DO1S:F!#Ko,:G!#Ko~!#Ko@!#KPv!v=%HO3S:I!#KP&:J!#31G!#A@'!#KzG!#Ko4!tI%KO2S:L!wc$m!wc&!|;/Q!#Kip:EQ:G!#@D~!#@DF:HQ4oQ9!#@DC:E!#@DlQ!#Kd-:D!#Kd~!#KdO:J!#GoI:M!#Kd+:L!#G_5:N!#Kd~!#Kd~!#Kd^:I!#Kd$:O!#KdV:P!#Kd2:K!#Kd?:Q!#Kdn!#Gn-:D!#Gn1:DQ9yO2S:R!#Gf,Q!#Ga':D!#E?%S!#Fp%:RO2S:T!#8&$!s<+!so%!#GW+UQ:1Q:SQ:T!sJ3!#GB$VO2Q:4Q:S!#G=?!#Fp':6Q:RQ:VQ!#F`^:8!tN$D!#E8%:D!#Ey&Q!#E%0U!#E%~!#E%u:I!#CPS:O!#E%4!#CM]!#9Y$W!#CM0W!#CM%!$3B$!#Bz6Q!#Bel!s+$!#B^J!t}%Y!#@:$:A!#@:,!#@/;YO1Q!#Ba$8X!sf$!#BaA\!#Ba6]!#Ba>]O3S:Z!#Ba+Z!#Ba5^!#Ba$bQ9K!#gO6_O2S:[!uM&D!#Ba0!#|w$2S:\!uX:[O1S:]!#Ba-^!#Ba~!#Ba~!#Ba8!v=%_O3S:`!#Ba'a!|iH!#Bab!tI%bO2S:c!wc$K!#Ba~!#Ba%\Q:^!#Ba~!#BaG_Q4oQ:H!#BaC\!#Baz[!#Ba~!#BaPa!#>lJd!#Ba,c!#>\6e!#Ba~!#Ba~!#Ba_`!#Ba%f!#BaWg!#Ba3b!#Ba@h!#Ba{[!#Ba2[!#Ba%i!#Ba8[!#Ba%j!#Ba&iO2S:!&`G%!s<+!so%!#Ba+lQ:1Q:jQ:k!sJ3!#Ba$m!#Ba%j!#BaLiQ:m!#Bac[Q:[!#Ba&[!#Ba9l!#Ba~!#Bav`!#BaTf!#Bao!#9Y$n!#Ba0n!#Ba%o!#Ba~!#BaW!t}%!&bL$Q:Y!#Ba-!#@/:p!#Ba'4?!sf$!#BaA`!#Ba6a!#Ba>aO3S:q!#Ba+q!#Ba5b!#Ba$eQ9J!#Ba55CO2S:r!uM&[!#Ba0!$?y$2S:s!uX:rO1S:t!#Ba-u!#Ba~!#Ba~!#Ba8!v=%vO3S:w!#Ba'x!|iH!#Bab!tI%yO2S:z!wc$b!#Ba~!#Ba%sQ:u!#Ba~!#BaGvQ4oQ:_!#BaCs!#Bazr!#Ba~!#BaPx!#>lJ{!#Ba,z!#>\6|!#Ba~!#Ba~!#Ba_w!#Ba%}!#BaW~!#Ba3y!#Ba?;0!#Ba{r!#Ba2r!#Ba$;1!#Ba8r!#Ba$;2!#B#%;1O2S;!&m,%!s<+!so%!#Ba';4Q:1Q;2Q;3!sJ3:!sF$5!#Ba$;2!#BaK;1Q;5!#BacrQ:r!#Ba&r!#Ba8;4!#Ba~!#Bavw!#BaT}!#Bao5CO2S;6!#Ba/;6!#Ba$;7!#Ba~!#BaW!t}%8!#@:%p!#Ba-!#@/9;8!#^D+_!sf$!#BaAc!#Ba6d!#Ba>dO3S;9!#Ba';9!#Ba5e!#Ba$iQ9I!#^D6fO2S;:!uM&r!#^D1!#?j%;;!uX::O1S;<!#Ba,;=!#^D~!#^D~!#^D9!v=$>O3S;?!#Ba&;@!|iH!#^Dc!tI$AO2S;B!wc$y!#Ba~!#Ba$;;Q;=!#Ba~!#BaF;>Q4oQ:v!#BaB;;!#Bay;:!#Ba~!#BaO;@!#>lI;C!#Ba+;B!#>\6D!#Ba~!#Ba~!#Ba^;?!#Ba$;E!#BaV;F!#Ba2;A!#Ba@G!#Baz;:!#Ba1;:!#Ba%H!#Ba7;:!#Ba%I!#Ba&HO2S;!'|%%!s<+!so%!#Ba+KQ:1Q;IQ;J!sJ3!#Ba$L!#Ba%I!#BaLHQ;L!#Bab;:Q;:!#Ba%;:!#Ba9K!#Ba~!#Bau;?!#BaS;E!#^DpfO2S;M!#Ba0M!#Ba%N!#^D~!#^DX!t}$O!#@:$;8!#@:,!#@/;O!#Ba'5C!sf$!#BaAg!#Ba6h!#Ba>hO3S;P!#Ba+P!#Ba5i!#Ba$nQ9H!#Ba6kO2S;Q!uM&:!#Ba1k!um&R!uX:QO1S;S!#Ba-T!#Ba~!#Ba~!#Ba9!v=$UO3S;V!#Ba'W!|iH!#Bac!tI$XO2S;Y!wc$A!#Ba~!#Ba%RQ;T!#Ba~!#BaGUQ4oQ;>!#BaCR!#BazQ!#Ba~!#BaPW!#>lJZ!#Ba,Y!#>\6[!#Ba~!#Ba~!#Ba_V!#Ba%\!#BaW]!#Ba3X!#Ba@^!#Ba{Q!#Ba2Q!#Ba%_!#Ba8Q!#Ba%`!#Ba&_O2S;!&k,%!s<+!so%!#Ba+bQ:1Q;`Q;a!sJ3!#Ba$c!#Ba%`!#BaL_Q;c!#BacQQ;Q!#Ba&Q!#Ba9b!#Ba~!#BavV!#BaT\!#BapkO2S;d!#Ba0d!#Ba%e!#Ba~!#BaX!t}$f!#@:%O!#Ba-!#@/:f!#^D+!#=c$!#BaAl!#Ba6m!#Ba>mO3S;g!#Ba+g!#Ba5n!#Ba$rQ9G!#Ba6oO2S;h!uM&Q!#Ba1o!um&i!uX:hO1S;j!#Ba-k!#Ba~!#Ba~!#Ba9!v=$lO3S;m!#Ba'n!|iH!#Bac!tI$!s'$p!wc$X!#Ba~!#Ba%iQ;k!#Ba~!#BaGlQ4oQ;U!#BaCi!#Bazh!#Ba~!#BaPn!#>lJ!$~',;p!#>\6!$~'~!$~'~!$~'_;m!#Ba%!$~'W;!$~'3;o!#Ba@u!#Ba{h!#Ba2h!#Ba%v!#Ba8h!#Ba%w!#Ba&vO2S;x!#:Q%w!#B=,h!#Ba,yQ:1Q;wQ;x!sJ3!#Ba$z!#Ba%w!#BaLvQ;z!#BachQ;h!#Ba&h!#Ba9y!#Ba~!#Bavm!#BaTs!#BapoO2S;{!#Ba0!&g^%;|!#Ba~!#BaX!t}$}!#@:%f!#Ba-!#@/:}!#Ba+k!sf$!#BaAp!#Ba6q!#Ba>qO3S;~!#Ba+~!#Ba5r!#Ba$uQ9F!#Ba54|O2S<0!uM&h!#Ba0!%SH$2S<1!uX9<0O1S<2!#Ba,<3!$u$~!$u$~!$u$9!v=$4O3S<5!#Ba&<6!|iH!$u$c!tI$7O2S<8!wc$o!#Ba~!#Ba$<1Q<3!#Ba~!#BaF<4Q4oQ;l!#BaB<1!#Bay<0!#Ba~!#BaO<6!#>lI<9!#Ba+<8!#>\5<:!#Ba~!#Ba~!#Ba^<5!#Ba$<;!#BaV<<!#Ba2<7!#Ba?<=!#Baz<0!#Ba1<0!#Ba$<>!#Ba7<0!#Ba$<?!#B#%<>O2S<!+VJ%!s<+!so%!#Ba'<AQ:1Q<?Q<@!sJ3:!sF$B!#Ba$<?!#BaK<>Q<B!#Bab<0Q<0!#Ba%<0!#Ba8<A!#Ba~!#Bau<5!#BaS<;!#Bao!#9Y$C!#Ba/<C!#Ba$<D!#Ba~!#BaW!t}%E!#@:%}!#@:,!#@/;E!#Ba+o!sf$!#BaAs!#Ba6t!#Ba>tO3S<F!#Ba'<F!#Ba5u!#Ba$yQ9E!#^D6vO2S<G!uM%<0!#^D1!#>G&H!uX:GO1S<I!#Ba-J!#^D~!#^D~!#^D9!v=$KO3S<L!#Ba'M!|iH!#^Dc!tI$NO2S<O!wc$7!#Ba~!#Ba%HQ<J!#Ba~!#BaGKQ4oQ<4!#BaCH!#BazG!#Ba~!#BaPM!#>lJP!#Ba,O!#>\6Q!#Ba~!#Ba~!#Ba_L!#Ba%R!#BaWS!#Ba3N!#Ba@T!#Ba{G!#Ba2G!#Ba%U!#Ba8G!#Ba%V!#Ba&UO2S<!+`q%!s<+!so%!#Ba+XQ:1Q<VQ<W!sJ3!#Ba$Y!#Ba%V!#BaLUQ<Y!#BacGQ<G!#Ba&G!#Ba9X!#Ba~!#BavL!#BaTR!#^DpvO2S<Z!#Ba0Z!#Ba%[!#^D~!#^DX!t}$\!#@:%E!#Ba-!#@/:\!$u$+|!sf$!#BaAw!#Ba6x!#Ba>xO3S<]!#Ba+]!#Ba5y!#Ba$}Q9D!#Ba6zO2S<^!uM&G!#Ba1z!um&_!uX:^O1S<`!#Ba-a!#Ba~!#Ba~!#Ba9!v=$bO3S<c!#Ba'd!|iH!#Bac!tI$eO2S<f!wc$N!#Ba~!#Ba%_Q<a!#Ba~!#BaGbQ4oQ<K!#BaC_!#Baz^!#Ba~!#BaPd!#>lJg!#Ba,f!#>\6h!#Ba~!#Ba~!#Ba_c!#Ba%i!#BaWj!#Ba3e!#Ba@k!#Ba{^!#Ba2^!#Ba%l!#Ba8^!#Ba%m!#Ba&lO2S<n!#:Q%m!#B=,^!#Ba,oQ:1Q<mQ<n!sJ3!#Ba$p!#Ba%m!#BaLlQ<p!#Bac^Q<!'c?&<^!#Ba9o!#Ba~!#Bavc!#BaTi!#BapzO2S<q!#Ba0q!#Ba%r!#Ba~!#BaX!t}$s!#@:%\!#Ba-!#@/:s!#^D+!#<@$!#BaA{!#Ba6|!#Ba>|O3S<t!#Ba+t!#Ba5}eQ7GQ92Q9C!#Ba6~O2S<u!uM&^!#Ba1~!um&v!uX:uO1S<w!#Ba-x!#Ba~!#Ba~!#Ba9!v=$yO3S<z!#Ba'{!|iH!#Bac!tI$|O2S<}!wc$e!#Ba~!#Ba%vQ<x!#Ba~!#BaGyQ4oQ<b!#BaCv!#Bazu!#Ba~!#BaP{!#>lJ~!#Ba,}!#>\5=0!#Ba~!#Ba~!#Ba_z!#Ba$=1!#BaV=2!#Ba3|!#Ba?=3!#Ba{u!#Ba2u!#Ba$=4!#Ba8u!#Ba$=5!#B#%=4O2S=6!#8&$!s<+!so%!#Ba'=7Q:1Q=5Q=6!sJ3:!sF$8!#Ba$=5!#BaK=4Q=8!#BacuQ<u!#Ba&u!#Ba8=7!#Ba~!#Bavz!#BaS=1!#Bap~O2S=9!#Ba/=9!#Ba$=:!#Ba~!#BaX!t}$;!#@:%s!#Ba-!#@/9=;!#Ba+z!sf$!#Ba@90!#Ba591!#Ba=91O3S=<!#Ba'=<!#Ba492!#Ba$6Q9B!#Ba593O2S==!uM&u!#Ba0!&g0$2S=>!uX:=O1S=?!#Ba,=@!#Ba~!#Ba~!#Ba8!v=%AO3S=B!#Ba&=C!|iH!#Bab!tI%DO2S=E!wc$|!#Ba~!#Ba$=>Q=@!#Ba~!#BaF=AQ4oQ<y!#BaB=>!#Bay==!#Ba~!#BaO=C!#>lJ!%4n'uQ=E!#>\6G!#Ba~!#Ba~!#Ba^=B!#Ba%H!#BaWI!#Ba2=D!#Ba@J!#Baz==!#Ba1==!#Ba%K!#Ba7==!#Ba%L!#Ba&KO2S=!,CN%!s<+!so%!#Ba+NQ:1Q=LQ=M!sJ3!#Ba$O!#Ba%L!#BaLKQ=O!#Bab==Q==!#Ba%==!#Ba9N!#Ba~!#Bau=B!#BaTH!#Bao!#9Y$P!#Ba0P!#Ba%Q!#Ba~!#BaW!t}%R!#@:$=;!#@:,!#@/;R!#Ba+~!sf$!#BaA4!#Ba65!#Ba>5O3S=S!#Ba+S!#Ba56!#Ba$9Q9A!#Ba52SO2S=T!uM&=!#Ba0!'&2$2S=U!uX:TO1S=V!#Ba-W!#Ba~!#Ba~!#Ba8!v=%XO3S=Y!#Ba'Z!|iH!#Bab!tI%[O2S=\!wc$D!#Ba~!#Ba%UQ=W!#Ba~!#BaGXQ4oQ=A!#BaCU!#BazT!#Ba~!#BaPZ!#>lJ]!#Ba,\!#>\6^!#Ba~!#Ba~!#Ba_Y!#Ba%_!#BaW`!#Ba3[!#Ba@a!#Ba{T!#Ba2T!#Ba%b!#Ba8T!#Ba%c!#Ba&bO2S=d!#:Q%c!#B=,T!#Ba,eQ:1Q=cQ=d!sJ3!#Ba$f!#Ba%c!#BaLbQ=f!#BacTQ=T!#Ba&T!#Ba9e!#Ba~!#BavY!#BaT_!#Bao!#9Y$g!#Ba0!'>e%=h!#Ba~!#BaW!t}%i!#@:%R!#Ba-!#@/:i!#Ba'93!sf$!#BaA7!#Ba68!#Ba>8O3S=j!#Ba+j!#Ba59!#Ba$<Q9@!#Ba55EO2S=k!uM&T!#Ba0!'E4$2S=l!uX:kO1S=m!#Ba-n!#Ba~!#Ba~!#Ba8!v=%oO3S=p!#Ba'q!|iH!#Bab!tI%rO2S=s!wc$[!#Ba~!#Ba%lQ=n!#Ba~!#BaGoQ4oQ=X!#BaCl!#Bazk!#Ba~!#BaPq!#>lJt!#Ba,s!#>\6u!#Ba~!#Ba~!#Ba_p!#Ba%v!#BaWw!#Ba3r!#Ba@x!#Ba{k!#Ba2k!#Ba%y!#Ba8k!#Ba%z!#Ba&!sS$!-NQ%!s<+!so%!#Ba+|Q:1Q=zQ={!sJ3!#Ba$}!#Ba%z!#BaLyQ=}!#BackQ=k!#Ba&k!#Ba9|!#Ba~!#Bavp!#BaTv!#Bao!#9Y$~!#Ba0~!#Ba$>0!#Ba~!#BaW!t}$>1!#@:%i!#Ba-!#@/9>1!#Ba'2S!sf$!#BaA:!#Ba6;!#Ba>;O3S>2!#Ba'>2!#Ba5<!#Ba$?!+$i%1PQ!'^A$=k!#^119!uZ&3!uE99NO1S>4!#BN,>5!#BN~!#BNb9R!{hH!#A`V9U!v_$r!#AJ~!#AJ$>3Q>5!#AJ~!#AJF5iQ4oQ=o!#AJB>3!#AJy9NQ5bQ!'a`~!'a`k!#>8$9Q!#>8$>6!#>8V>7!#>829T!#>8?>8!#>8z9N!'K+2N!#>8$>9!#>879N!#>8$>:!#=V%>9O2S>!-4m%!s<+!so%!#>8'><Q:1Q>:Q>;!sJ3:!sF$=!#>8$>:!#>8K>9Q>=!#>8b9NQ9N!'I7&N!#>88><!#>8~!#>8u9Q!#>8S>6!#Ysp!y&$>!#>8/>>!s=&?!#>8~!#>8K!'i{$>1!#;i,!#;^;]!#=}'5E!{:%!#=}@=!#=}6>!#=}>>O3S>@!#=}+@!#=}5?e!+-q,!s$;g031U!t30!+7:$!t6$O2S>AQ8VQ27Q>AQ8Z!s/']!s/'a!s/'d!s/'h!s/'m!s/'q!s/'t!s/'x!s/'|!s/&91!s/'5!s/'8!s/';!s/'>Q2[Q>A!/FuDS>BO4S>CeQ>Cg032^p,2fxQ1Qg033jS>DQ3!+n7Q7YO1S>EO1!s$?S>!/L3$5Q2]!s/-[Q25!+d|%>GQ2[Q1pQ7_!sW%HQ7aQ88Q>Bp+03jQ6eQ6f!+0\$Q1!-w$/g0358Q7:Q1zO1S>IQ27Q7_Q6p!'^R$!s4,!/+q'>J!s<&7\!sE,5]!sS/5^!s40_!s40`!s40a!s4+79!s/'Z!s/':!+\1;!-QN5>KO1S>L!sb'[Q79!sh'!-SF03r!s\/M!s/$2!tA11Q!+[I$S>NO1S>O!sD3!s%_!t@&!s$HS>PO1S>QO1S>R!vT,6u!vb/6v!s40w!s40x!s4'g036AS>S!v81!+SI,12Q!,ue0S>TO1O2S>UQ7:g037IS>V!,R1&>W!vR,!sw$>L!s72!t001Q1T!s~,X!s~%Y!sV&>SQ>YQ!sx->W!w74!sj%:!sj,Z!yO,!sK$3qO1S>[!s</5t!s4/9!{6,>U!v@,74!vN/75!s406!s407O1Q2[!|s%3!s$aS>\Q27g037gS>]g038mS>^!+-0&bQ>O!+:J$>]Q!s=%5E!s=$R!s=22SQ5b!tk$3O1!sB293!sB'2!sB48~!sB'1!sB5z!sB'0!sB5v!sB&6~!sB44|!sB'}!s^5o!sB'|!sB5k!sB'{!sB5f!sB'z!sB45C!sB'y!s^5_!sB'^!tv5?!sB&5b!s^5X!w,$JO4Q2[Q>]!xXCS>_Q>EQ!+?<$!+Jr'!+Ja'86Q!+@I4!{|%7f!{-%`!+?{4!#6j%Q!sB8:!s=85]!s=9^!s=9_!s=9`!s=9a!s=9b!s=86!tA96q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!y>972!s=93!s=94!s=95!s=96!s=97!s=%!+Gr,!s$`!t-$SQ8U!s/'Y!s/'\!s/'`!s/'c!s/'g!s/'l!s/'p!s/'s!s/'w!s/'{!s/&90!s/'4!s/'7!s/':!s/'=Q2[Q8S!~pEaO3Q2[!#Fk%8SO2O1Q>a!s9&!s%%7_Q1fO2Q5eO2Q7!'0_$9S>bQ7EQ4]Q2ag03:3S>cQ4a!,%k$2S>dQ2cQ!s9,Q!sU$O4S>eO2Q1?Q>dg03;<Q1QQ>DQ>FQ4wQ>GQ>Hg03<=Q1w!#DC%3^!y|$eO2Q>BO5Q!,&v&8Q>eO3dQ4xg03=IS>fQ16f0O1Q16f1!,FC$1?Q16f2O1f1f0O!/|E$fQ5pf3f2O2!s/%1O2O3S>g!#Mn$!sI,!-M|$!s/$0O2!sc&6f3O1!sA$!,sJ%S>hQ>g!sB&4O1!t$$!sB&g03=g!,lO%3f0n20!#Kb&12!s-%0i2S2b!#N+$Si2T2b!-O^$T!s+$QS>iQ!uM4>hpB112S!s+$T!s+$QS>jf0Q1<Q1xQ1GQ1wO1S>!#ka&1wO!,V{&!,IE$1x!uO$Q1<Q>kO2O3d!-<q%Df4f3!u#&!-2w-Pg03>KS>l!+RK%k!+U1->mg03?PQ>bO1S>n!w-%PQ24!#O|%!/rL$3@Tg03A\Q7ag03BdO2Q>nO2O2Q2]O3S>oQ!,-i&!w?%S>p!,-u%!-yE6!t`$CgS>q!#Nr+>mQ>bO4!,y84!-z|3!sA%f0Q!,$L$!u7$Dk!u7&rO2O1g03EmS>sQ>!/|$'3G4!sH&tO3!so$!#Q}$!#S2%2O2!vO/Q!vJ+l!vJ0uQ!v@0!um+!ud+n!ud8Q!u_0u!u_:l!u_CuQ!uU%Q>sQ>u!su'!uF9!,}5In!tB1S>v!,}89!%3v%!,}8B40!xl%w!--DR!w=2n!w=0x!w==!t84!w43x!w4/>v!vt5x!vt/x!vt;!tl0o!tl0yQ>nf1!tl5!v2+1!y'Fy!y':o!y':1!u5'y!u5/y!u59!x{I42!x{3z!x{942!x{J4!x{%{!x{S!w/'41!+_}->nf3!w+51@f!''P$!t54!w%2!sx%2!x%0|!y30z!v|+4!v|'|!v|/|!v|;!t`47!t`$!u{%5!xlE!ti%3!ti0}!y#943!y#:5!u%'}!u%/}!u%7!x}J6!x}3~!x}:6!x}J8f!-:=U!vx29!vx-7!vxK6!vx/?0!xc0~!v`+8!v`&?0!v`-?0!v`9!t577!t501!x/:7!x/:9!tM'1!tM/1!tM5!x,J:!x,2?2!x,::!x,J<!x,W!vD59!~20!vA,?2!v%+<Q!,@N,4:!vu03!v</3!v<7!v#3!/#p1S?4!t7+!,FN$zO1S?5g03H7S?6Q!s%L!s{&9fg03I9S?7Q5b!#C&&@!tH&!0/+'3O!036$S?8!vM&3Q:FQ!s[72:!sH,]!sH9=!sH,t!sH9C!sH+;<!sH9F!sH,S!sH9I!sH,j!sH9K!sH+<2!sH9N!sH,I!sH9Q!sH,`!sH9T!sH,w!sH9V!sH+=?!sH9X!sH,V!sH9Z!sH,m!sH&>QO2S?9O3Q>4!s9'NO2S?:!z-+S?;!#vg+!{/%!yv2!{/+;!{/0<Q>I!{/+<!{/'_!{/><!#3@9>Q?5Q!zwX!v#6<Q!z_C<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_3!zT'!zI,!#7@$ef0O1Q?;Q>iQ!#Pf'{Q?5!#P^&z!#P^2{!#P^'?5O!#P^-!#<e&!0Ez$z!,sv&<!sj$dO3Q?5O3Q!,VG$?5!sQ$!zr3>!zr:@f0!zql>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqG012Nf1Q1{f0O6!yV5=!yV:?!{:$!yWj=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWF+049Q1Og03J6S?=!-$_]!s['2dsQ9c!t]6?!y=&S?>O2S??f0!$Cl~!$Cl$!$43>7SQ4oQ!+np'!$C+D3dQ7UQ:<O2!$3F$!,c0sS?@Q3d!/u0+MO2S?AQ9cO2eQ7PQ5e!vr$e!$=U&c!+Z]'S?B!,KP%!#dj$!vx~!vxF!+h&$!,re+!vxG:=f0!vw|Q3dQ9z!v@&eQ3^Q1qQ??O2g03KFS?CQ5bQ?>O2O6OC!0[KN!#5p0?O3S?DQ?!02F$O<Q!|_`!#6tA@!#6t,S?E!}/%:D!sP8!#6|$S?FO2S?G!}/~!}/N!+TO'!}/LW!}/~HQ3dQ?AQ:D!|z9:D!|z-I!|z~!|zS!+M@$!|zRX!|z~!t/$R!|z3GO2Q!|u&F!|uXQ?EQ:FQ?GO3S?JQ?J!|rk!|uBA!#@kCA!#@k,S?K!}?&[!sP9=!}?%LO2S?M!}?~!}?O`!}?Sn!}?~N!}?'[!}?:[!}?-O!}?~!}?Tf!}?Vo!}?~!}?$i!}?3M!}?,L!}?ZKQ:]Q?MO3S?PQ?P!}?n!}BBB!}BDB!#K/CB!#K/,S?Q!}d&r!sP9C!}d%RO2S?S!}d~!}dOw!}dR;6!}d~T!}d'r!}d:r!}d-U!}d~!}dT}!}dU;7!}d~!t/$1!}d3S!}d,R!}dZQQ:tQ?SO3S?VQ?V!}dq!}gBC!}gDC!}gDC!#UpCC!#Up,S?W!~1%;:!sP9F!~1%XO2S?Y!~1~!~1N!'yX'!~1LM!~1~Z!~1&;:!~19;:!~1-[!~1~!~1S!'rI$!~1RN!~1~!~1$H!~13Y!~1,X!~1ZWQ;<Q?YO3S?\Q?\!~1t!~4BD!~4DD!~4DD!~4DD!#`~CD!#`~,S?!/Rz$Q;Q!sP9I!~V%^O2S?_!~V~!~VOV!~VSd!~V~`!~V'Q!~V:Q!~V-a!~V~!~VT\!~VVe!~V~!~V$_!~V3_!~V,^!~VZ]Q;SQ?_O3S?bQ?b!~Vw!~YBE!~YDE!~YDE!~YDE!~YDE!#lYCE!#lY,S?!,x&$Q;h!sP9K!~{%dO2S?e!~{~!~{Om!~{S{!~{~f!~{'h!~{:h!~{-g!~{~!~{T!#hYU;|!~{~!~{$v!~{3e!~{,d!~{ZcQ;jQ?eO3S?hQ?h!~{z!~~BF!~~DF!~~DF!~~DF!~~DF!~~DF!#xYCF!#xY,S?!-'}$Q<0!sP9N!#3H$jO2S?k!#3H~!#3HL!'JN'!#3HJ<C!#3H}l!#3H%<0!#3H8<0!#3H,m!#3H~!#3HQ!'C?$!#3HP<D!#3H~3dQ<>!#3H2k!#3H+j!#3HYiQ<2Q?kO3S?nQ?n!#3H|!#3KAG!#3KCG!#3KCG!#3KCG!#3KCG!#3KCG!#3KCG!$+~CG!$+~,S?o!#3m%G!sP9QO2O2S?pO2S?q!#3m~!#3mML!#3mRZ!#3m}r!#3m&G!#3m9G!#3m,s!#3m~!#3mRR!#3mU[!#3m~3dQ<U!#3m2q!#3m+p!#3mYoQ<IQ?qO3S?tQ?t!#3m~!#3pBH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!$9pCH!$9p,S?u!#4:%^!sP9TO2O2S?vO2S?w!#4:~!#4:Mc!#4:Rq!#4:}x!#4:&^!#4:9^!#4:,y!#4:~!#4:Ri!#4:Ur!#4:~3dQ<l!#4:2w!#4:+v!#4:YuQ<`Q?wO3S?zQ?z!#4:~!#4=EI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!$G/CI!$G/,S?{!#4_%u!sP9VO2O2S?|O2S?}!#4_~!#4_Mz!#4_Q=9!#4_}~!#4_&u!#4_9u!#4_+@0!#4_~!#4_Q!&oz$!#4_P=:!#4_~3dQ=4!#4_2}!#4_+|!#4_Y{Q<wQ?}O3S@1Q@1!#4_~!#4_%!#4bAJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!$TkCJ!$Tk,S@2!#5+$==!sP9XO2O2S@3O2S@4!#5+~!#5+L!&iT'!#5+KP!#5+|@5!#5+%==!#5+8==!#5+,6!#5+~!#5+RH!#5+UQ!#5+~3dQ=K!#5+1@4!#5+'@3!#5+X@2Q=?Q@4O3S@7Q@7!#5+~!#5++!#5/AK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!$btCK!$bt,S@8!#5Q%T!sP9ZO2O2S@9O2S@:!#5Q~!#5QMY!#5QRg!#5Q};!#5Q&T!#5Q9T!#5Q,<!#5Q~!#5QR_!#5QUh!#5Q~3dQ=b!#5Q2:!#5Q+9!#5QY8Q=VQ@:O3S@=Q@=!#5Q~!#5Q/!#5TAL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!$qJCL!$qJ,S@>!#5v%kQ?9!#5V~!#5VMp!#5VR~!#5V}?!#5V&k!#5V9k!#5V,@!#5V~!#5VRv!#5VT>0!#5V~3dQ=y!#5V1?9O2S@A!#5Y%>QO2S@B!#5\W>!$yV&S@CQ@C!#5\~!#5\2!#5_AM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!%$'5S@!2%X%9NQ?!#D?~!#D?M!-zp'!#5gJ>>!#5g}E!#5g%9N!#5g89N!#5g,F!#5g~!#5gQ!&?Y$!#5gQ?!#5g~3dQ>9!#5g2:O2S@G!#5g&NO2S@H!#5gWD!%07&S@IQ@I!#5g%g03LVS@J!%POF!1rMG4!1rMI4!1rMRfPQ@J!tl>O!%8g9QQ!2^S'!t}7!1Eo0!2]Y5Q!&;2$!u:/1@fS!%Vu,!1F2J!#95L!#98AN!%3~&@KO2S@LO3S@M!#9A8N!%&H&@!yQ$OO3S@P!#9J8N!$xZ&@QO2S@RO3S@S!#9S8N!$nG&@TO2S@UO3S@V!#9\8N!$cg&@WO2S@XO3S@Y!#9e8N!$Xb&@ZO2S@[O3S@\!#9n8N!$M8&@]O2S@^O3S@_!#9w8N!$AA&@`O2S@aO3S@b!#:$8N!$4}&@cO2S@dO3S@e!#:18N!$$<&@fO2S@gO3S@h!#::8N!#s-&@iO2S@jO3S@k!#:C8N!#eS'lO2S@mO3S@n!#:L8N!#WS'oO2S@pO3S@q!#:U+r!~L,sQ7G!|=5N!|=:PQ1{Q@s!|>/!#3oM@sQ@s!#3a%S@t!|w%Q@s!t@$O2S@u!|Z$!#69$Q@sO2S@v!}0;PO4S@w!}36R!}3-!2P<5S@xQ2`Q!2_#&Q@sO3S@yO2S@zO2S@{O2S@|O2S@}O2f@Q7GQ@tQ@}f0!s1$uQ@|Q7Gg03M0S@~Q1QQ@s!-~o%@KO5Q1PQ!s=+!-ZH$@NO5SA0!s@1[!s@$QO5SA1!s@1r!s@$TO5SA2!s@0!,`=$@WO5SA3!s@1Q!s@$ZO5SA4!s@1h!s@$]O5SA!tj1!+f2$@`O5SA6!s@1G!s@$cO5SA7!s@1^!s@$fO5SA8!s@1u!s@$iO5SA9!s@0!'P^$@lO5SA:!s=-T!s=$oO5SA;O2SA<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2g03N2SAF!sv$r!wH+!#Bj$Q!s>&q!s>,=kQ?9!s>'n!s>-TQ@p!s>'k!s>-=Q@m!s>'h!s>,<uQ@j!s>'e!s>-^Q@g!s>'b!s>-GQ@d!s>'_!s>-0Q@a!s>'\!s>,;hQ@^!s>'Y!s>-QQ@[!s>'V!s>-:Q@X!s>'S!s>,:rQ@U!s>'P!s>-[Q@R!s>'M!s>-DQ@Og03O@SAG!#9V&c!sF,!#Bm~!#BmC9jQ7?!%F:N!%WX$:<Q:<!~]$!#Bqw!v1e9qQ9r!/C_0XO3SAH!trkSAI!tugtQ9u!/AK0!tu$J!tukQ3dQ9zQ4~O2eSAKO8QAIQA!z3g:MQ:NQ!vooL!#L62?I!&b0%!#K}i:PQ:QQ!v{q:R!v{'M!#gs&OO2SAN!#gv&NO2SAOO6SAP!uV0!1B9$9zQ:DO2SAQ!ug&9c!#F8'!#Nh~!~n$g03P\SAR!~~9!#3=?sQ!%HH0!sS?!%E0$!#3j'!#3lF!v;%:=Q:W!&u$$:XQ:<!v8%!#3yx5=Q!wJ%:R!wJ&eQANQAOO6O=!|CmdQ:e!|CpS!|C4O!|CrgQ:h!|Csi!|C'T!|C'RO2SAU!|C'QO2SAVO6SAW!|C:[O2SAX!ug&!|C~!|C4Q!|>^`!|>If!|>^n!|>&o!|>~!|>'X!x:&!|>+UQAV!|>q{Q:|!|>pY!|>4U!|>r~Q;0!|>r;1!|>'Z!|>'UO2SA[!|>'TO2SA\O6SA]!|>:rO2SA^!ug&!|>~!|>pw!|>I}!|>];6!|>%;7!|>~!|>'^!x:&!|>+[QA\!|>p;CQ;D!|>p_!|>4[!|>q;FQ;G!|>sH!|>'`!|>'XO2SAa!|>'WO2SAbO6SAc!|>9;:O2SAd!ug&!|>~!|>o!%D-,!sS?!%@n$!|>ZM!|>&N!|>~!|>'d!x:&!|>+aQAb!|>qZQ;[!|>p!#qC3?a!|>r]Q;^!|>s_!|>'f!|>'[O2SAg!|>'ZO2SAhO6SAi!|>:QO2SAj!ug&!|>~!|>pV!|>I\!|>^d!|>&e!|>~!|>'j!x:&!|>+gQAh!|>qqQ;r!|>pk!|>4g!|>rtQ;u!|>sv!|>'l!|>'^O2SAm!|>']O2SAnO6SAo!|>:hO2SAp!ug&!|>~!|>pm!|>Is!|>^{!|>&|!|>~!|>'!,rn$v!|>,mQAn!|>p<9Q<:!|>pq!|>4m!|>q<<Q<=!|>r<>!|>'r!|>'aO2SAs!|>'`O2SAtO6SAu!|>9<0O2SAv!ug&!|>~!|>o!%<#,!sS?!%8g$!|>Y<C!|>%<D!|>~!|>'v!x:&!|>+sQAt!|>qPQ<Q!|>pw!|>4s!|>rSQ<T!|>sU!|>'x!|>'dO2SAy!|>'cO2SAzO6SA{!|>:GO2SA|!ug&!|>~!|>pL!|>IR!|>^Z!|>&[!|>~!|>'|!x:&!|>+yQAz!|>qgQ<h!|>p}!|>4y!|>rjQ<k!|>sl!|>'~!|>'gO2SB0!|>'fO2SB1O6SB2!|>:^O2SB3!ug&!|>~!|>pc!|>Ii!|>^q!|>&r!|>~!|>&!wE%<l!|>+B0QB1!|>q~Q=0!|>oB4!|>3@0!|>q=2Q=3!|>r=4!|>&B5!|>'jO2SB6!|>'iO2SB7O6SB8!|>:uO2SB9!ug&!|>~!|>pz!|>H!%+s$!|>Y=9!'pP%:!|>~!|>'9!x:&!|>+6QB7!|>p=FQ=G!|>p:!|>46!|>rIQ=J!|>sK!|>';!|>'mO2SB<!|>'lO2SB=O6SB>!|>9==O2SB?!ug&!|>~!|>o!%'E,!|>@H!|>^P!|>&Q!|>~!|>'?!x:&!|>+<QB=!|>q]Q=^!|>p@!|>4<!|>r`Q=a!|>sb!|>'A!|>'pO2SBB!|>'oO2SBCO6SBD!|>:TO2SBE!ug&!|>~!|>pY!|>I_!|>^g!|>&h!|>~!|>'E!x:&!|>+BQBC!|>qtQ=u!|>pF!|>4@!|>rwQ=x!|>sy!|>'GQ@AQ@BO6SBH!|$:kO2SBI!uQ&!|$~!|$pp!|$Iv!|$^~!|$%>0!|$~!|$'I!w|&!|$'!w{&!|$n9SQ9V!|$pJ!|$4F!|$q>7Q>8!|$r>9!|$'KQ@GQ@HO6SBL!|$99NO2SBM!uQ&!|$~!|$o!$ru,!sS?!$o]$!|$Y>>!|$&?!|$~!|$'M!w|&!|$+!w{%O=Q7GQA0QAE!$X1&r!$_l'!$[a2!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a$GQ@MQ!04A$!s>%!{=~!{=$!zQ@:IQ7?!&pLN!$[A%WQ:W!$[A|ALQAMO8!s-%QASQ!$Ix7:R!$Ix$B!&fd$OQ:D!#34~!#34e!$Rc$!$IxO!wa+!#34MX!$Ix/W!#34~5=Q!wE%:i!wE&!$Ix/!x-%YQ!$Eh7:R!$Eh$BO!x-$U!x-~!x-q!$EhN!x-Y!$Eh-!x-~!x-%!wE$;1!x-,!$Eh+!x-%_Q!$AX7:R!$AX$BP!x-$[!x-~!x-p!$AXO!x-Z!$AX,!x-~!x-%!wE$;H!x-,!$AX+!x-%eQ!$=H7:R!$=H$B!$bU$a!x-~!x-q!$=HN!x-Z!$=H,!x-~!x-%!wE$;_!x-,!$=H+!x-%kQ!$987:R!$98$BR!x-$g!x-~!x-q!$98N!x-Z!$98,!x-~!x-%!wE$;v!x-,!$98+!x-%qQ!$5$7:R!$5$$BS!x-$m!x-~!x-p!$5$O!x-Y!$5$-!x-~!x-%!wE$<>!x-,!$5$+!x-%wQ!$0p7:R!$0p$B!&zV$s!x-~!x-q!$0pN!x-Z!$0p,!x-~!x-%!wE$<U!x-,!$0p+!x-%}Q!$+`7:R!$+`%U!x-$y!x-~!x-q!$+`N!x-Z!$+`,!x-~!x-%!wE$<l!x-+!$+`,!x-$B4Q!$$P7:R!$$P%VQ!$$P$!x-~!x-p!$$PN!x-Y!$$P-!x-~!x-%!wE$=4!x-,!$$P+!x-%:Q!#|@7:R!#|@%W!x-$6!x-~!x-p!#|@O!x-Z!#|@,!x-~!x-%!wE$=K!x-,!#|@+!x-%@Q!#x07:R!#x0%X!x-$<!x-~!x-q!#x0N!x-Z!#x0,!x-~!x-%!wE$=b!x-,!#x0+!x-%FQ!#t67:R!#t6%Y!x-$@!x-~!x-q!#t6N!x-Z!#t6,!x-~!x-%!wE$=!#?e&!#t6/!x-%JQ!#p<7:R!#p<%Z!x-$F!x-~!x-p!#p<O!x-Y!#p<-!x-~!x-%!wE$>9!x-,!#p</1QAD!#p<,!%Ph%!#p<3!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>+!#p<1!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>'!#p<%GQ@PQ!0a\$!s>%!#o|~!#o|D`Q7?!'W1N!#o|%nQ:n!#o|}SQATO8!s-%!#jt<i!#jt%[Q!#jt%[!~t~!~th!#oO$!#jtO`!~tUo!#jt/n!~t~!~t$!wE$;1!wE&!#jt/!x-%!#jt:i!#jt%\Q!#jt%!x-~!x-n!#jtP!x-Y!#jt,!x-~!x-%!wE$;H!x-,!#jt+!x-%!#jt:i!#jt%]Q!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$;_!x-,!#jt+!x-%!#jt:i!#jt%!%@v$g!x-~!x-q!#jtO!x-Y!#jt,!x-~!x-%!%@v$v!x-,!#jt+!x-%!#jt:i!#jt%_Q!#jt%!x-~!x-n!#jtP!x-X!#jt-!x-~!x-%!wE$<>!x-,!#jt+!x-%!#jt:i!#jt%!'Oi$s!x-~!x-q!#jtO!x-Y!#jt,!x-~!x-%!wE$<U!x-,!#jt+!x-%!#jt:i!#jt%aQ!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$<l!x-+!#jt,!x-$!#jt;i!#jt%bQ!#jt%!x-~!x-o!#jtO!x-X!#jt-!x-~!x-%!wE$=4!x-,!#jt+!x-%!#jt:i!#jt%cQ!#jt%!x-~!x-n!#jtP!x-Y!#jt,!x-~!x-%!wE$=K!x-,!#jt+!x-%!#jt:i!#jt%dQ!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$=b!x-,!#jt+!x-%!#jt:i!#jt%!$bW&!x-~!x-p!#jtO!x-Y!#jt,!x-~!x-%!wE$=!#?e&!#jt/!x-%!#jt:i!#jt%fQ!#jt%!x-~!x-n!#jtP!x-X!#jt-!x-~!x-%!&N3$9!x-,!#jt/2QAC!#jt,!&<D%!#jt3!s>'!#jt2!s>+!#jt1!s>+!#jt1!s>'!#jt2!s>+!#jt1!s>+!#jt1!s>+!#jt1!s>'!#jt2!s>+!#jt1!s>+!#jt$GQ@SQ:!u~-!#j\~!#j\DwQ7?!+8%N!#j\$;6Q;6!#j\}YQAZO8!s-%!#eT;;1!#eT%gQ!#eT%r!~\~!~\h}Q!#eTSw!~\T;7!#eT-;6!~\~!~\$!wE$;H!wE&!#eT/!x-%!#eT9;1!#eT%hQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$;_!x-,!#eT+!x-%!#eT9;1!#eT%iQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$;v!x-,!#eT+!x-%!#eT9;1!#eT%!%q|$m!x-~!x-p!#eTP!x-X!#eT,!x-~!x-&!wE$<>!x-,!#eT+!x-%!#eT9;1!#eT%kQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$<U!x-,!#eT+!x-%!#eT9;1!#eT%!'{$$y!x-~!x-q!#eTO!x-Y!#eT+!x-~!x-&!wE$<l!x-+!#eT,!x-$!#eT:;1!#eT%mQ!#eT%!x-~!x-o!#eTO!x-X!#eT,!x-~!x-&!wE$=4!x-,!#eT+!x-%!#eT9;1!#eT%nQ!#eT%!x-~!x-n!#eTP!x-Y!#eT+!x-~!x-&!wE$=K!x-,!#eT+!x-%!#eT9;1!#eT%oQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$=b!x-,!#eT+!x-%!#eT9;1!#eT%pQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$=!#?e&!#eT/!x-%!#eT9;1!#eT%qQ!#eT%!x-~!x-n!#eTP!x-X!#eT,!x-~!x-&!wE$>9!x-,!#eT/3QAB!#eT+!&zX&!#eT2!s>+!#eT1!s>,!#eT0!s>,!#eT0!s>+!#eT1!s>,!#eT0!s>,!#eT0!s>,!#eT0!s>+!#eT1!s>,!#eT$GQ@VQ!1T2$!s>%!#e<~!#e<C;?Q7?!+k4N!#e<%MQ;M!#e<}_QA`O8!s-%!#`4<H!#`4%!+;#$aQ;:!~D~!~Dg!#dg$!#`4O!wa+!~DNN!#`4/M!~D~!~D$!wE$;_!wE&!#`4/!x-%!#`4:H!#`4%s!x-$g!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$;v!x-,!#`4+!x-%!#`4:H!#`4%t!x-$m!x-~!x-p!#`4O!x-Y!#`4-!x-~!x-%!wE$<>!x-,!#`4+!x-%!#`4:H!#`4%u!x-$s!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$<U!x-,!#`4+!x-%!#`4:H!#`4%!&Jj$y!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!&Jj$l!x-+!#`4,!x-$!#`4;H!#`4%wQ!#`4$!x-~!x-p!#`4N!x-Y!#`4-!x-~!x-%!wE$=4!x-,!#`4+!x-%!#`4:H!#`4%x!x-$6!x-~!x-p!#`4O!x-Z!#`4,!x-~!x-%!wE$=K!x-,!#`4+!x-%!#`4:H!#`4%y!x-$<!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$=b!x-,!#`4+!x-%!#`4:H!#`4%z!x-$@!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$=!#?e&!#`4/!x-%!#`4:H!#`4%{!x-$F!x-~!x-p!#`4O!x-Y!#`4-!x-~!x-%!wE$>9!x-,!#`4/4QAA!#`4,!'[L%!#`43!s>'!#`42!s>+!#`41!s>+!#`41!s>'!#`42!s>+!#`41!s>+!#`41!s>+!#`41!s>'!#`4%GQ@YQ!1qE$!s>%!#_t~!#_tDVQ7?!,@RN!#_t%dQ;d!#_t}eQAfO8!s-%!#Zl<_!#Zl%!&f$$gQ;Q!~+~!~+h!#_G$!#ZlOV!~+Ue!#Zl/d!~+~!~+$!wE$;v!wE&!#Zl/!x-%!#Zl:_!#Zl%}Q!#Zl%!x-~!x-n!#ZlP!x-X!#Zl-!x-~!x-%!0Zl$>!x-,!#Zl+!x-%!#Zl:_!#Zl%!+c8$s!x-~!x-q!#ZlO!x-Y!#Zl,!x-~!x-%!wE$<U!x-,!#Zl+!x-%!#Zl:_!#Zl$C0Q!#Zl%!x-~!x-o!#ZlO!x-Y!#Zl,!x-~!x-$!wE%<l!x-+!#Zl,!x-$!#Zl;_!#Zl$C1Q!#Zl%!x-~!x-o!#ZlO!x-X!#Zl-!x-~!x-%!wE$=4!x-,!#Zl+!x-%!#Zl:_!#Zl$C!ty$@6!x-~!x-p!#ZlP!x-Y!#Zl,!x-~!x-%!t8%K!x-,!#Zl+!x-%!#Zl:_!#Zl$C3Q!#Zl%!x-~!x-o!#ZlO!x-Y!#Zl,!x-~!x-%!wE$=b!x-,!#Zl+!x-%!#Zl:_!#Zl$C4Q!#Zl%!x-~!x-o!#ZlO!x-Y!#Zl,!x-~!x-%!wE$=!#?e&!#Zl/!x-%!#Zl:_!#Zl$C5Q!#Zl%!x-~!x-n!#ZlP!x-X!#Zl-!x-~!x-%!wE$>9!x-,!#Zl/5QA@!#Zl,!+6x%!#Zl3!s>'!#Zl2!s>+!#Zl1!s>+!#Zl1!s>'!#Zl2!s>+!#Zl1!s>+!#Zl1!s>+!#Zl$GQ@\Q;!t--!#ZT~!#ZTDmQ7?!,h'N!#ZT%{Q;{!#ZT}kQAlO8!s-%!#UL<v!#UL$C6Q!#UL%h!}l~!}lh!'JnT!wa+!}lN|!#UL/{!}l~!}l$!wE$<>!wE&!#UL/!x-%!#UL:v!#UL$C7Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$<U!x-,!#UL+!x-%!#UL:v!#UL%8Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$<l!x-+!#UL,!x-$!#UL;v!#UL%!'>>&!x-~!x-p!#ULO!x-X!#UL-!x-~!x-%!'>>&!x-+!#UL+!x-%!#UL:v!#UL%:Q!#UL%!x-~!x-n!#ULP!x-Y!#UL,!x-~!x-%!wE$=K!x-,!#UL+!x-%!#UL:v!#UL%;Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$=b!x-,!#UL+!x-%!#UL:v!#UL%<Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$=!#?e&!#UL/!x-%!#UL:v!#UL%!s4$@F!x-~!x-p!#ULP!x-X!#UL-!x-~!x-%!tC$>9!x-,!#UL/6QA?!#UL+!+e+&!#UL2!s>+!#UL1!s>,!#UL0!s>,!#UL0!s>+!#UL1!s>,!#UL0!s>,!#UL$GQ@_Q!2Cc$!s>%!#U4~!#U4C<5Q7?!-1oN!#U4$<CQ<C!#U4}qQArO8!s-%!#P+;<>!#P+%>Q!#P+$<0!}T~!}Tg!#T_$!#P+O!wa+!}TM<D!#P+-<C!}T~!}T$!'tx&!wE%!#P+/!x-%!#P+9<>!#P+%!,<c$y!x-~!x-q!#P+N!x-Z!#P++!x-~!x-&!wE$<l!x-+!#P+,!x-$!#P+:<>!#P+%@Q!#P+$!x-~!x-p!#P+N!x-Y!#P+,!x-~!x-&!wE$=4!x-,!#P++!x-%!#P+9<>!#P+%A!x-$6!x-~!x-p!#P+O!x-Z!#P++!x-~!x-&!wE$=K!x-,!#P++!x-%!#P+9<>!#P+%B!x-$<!x-~!x-q!#P+N!x-Z!#P++!x-~!x-&!wE$=b!x-,!#P++!x-%!#P+9<>!#P+%C!x-$@!x-~!x-q!#P+N!x-Z!#P++!x-~!x-&!wE$=!#?e&!#P+/!x-%!#P+9<>!#P+%D!x-$F!x-~!x-p!#P+O!x-Y!#P+,!x-~!x-&!wE$>9!x-,!#P+/7QA>!#P+,!,5p%!#P+3!s>'!#P+2!s>+!#P+1!s>+!#P+1!s>'!#P+2!s>+!#P+$GQ@bQ!2Pn$!s>%!#Ol~!#OlDLQ7?!-MnN!#Ol%ZQ<Z!#Ol}wQAxO8!s-%!#Jd<U!#Jd%!,Q`$yQ<G!}<~!}<hR!#JdTL!}<U[!#Jd/Z!}<~!}<$!1lS$l!wE&!#Jd/!x-$!#Jd;U!#Jd%FQ!#Jd%!x-~!x-o!#JdO!x-X!#Jd-!x-~!x-%!wE$=4!x-,!#Jd+!x-%!#Jd:U!#Jd%GQ!#Jd%!x-~!x-n!#JdP!x-Y!#Jd,!x-~!x-%!wE$=K!x-,!#Jd+!x-%!#Jd:U!#Jd%HQ!#Jd%!x-~!x-o!#JdO!x-Y!#Jd,!x-~!x-%!wE$=b!x-,!#Jd+!x-%!#Jd:U!#Jd%!'~h&!x-~!x-p!#JdO!x-Y!#Jd,!x-~!x-%!'~h&!x-'!#Jd,!x-%!#Jd:U!#Jd%JQ!#Jd%!x-~!x-n!#JdP!x-X!#Jd-!x-~!x-%!wE$>9!x-,!#Jd/8QA=!#Jd,!,Y<%!#Jd3!s>'!#Jd2!s>+!#Jd1!s>+!#Jd1!s>'!#Jd%GQ@eQ!2XY$!s>%!#JL~!#JLDcQ7?!-d$N!#JL%qQ<q!#JL}}QA~O8!s-%!#ED<l!#ED%KQ!#ED%^!||~!||hi!#EDTc!||Ur!#ED/q!||~!||$!wE$=4!wE&!#ED/!x-%!#ED:l!#ED%LQ!#ED%!x-~!x-n!#EDP!x-Y!#ED,!x-~!x-%!wE$=K!x-,!#ED+!x-%!#ED:l!#ED%!+6|$<!x-~!x-q!#EDO!x-Y!#ED,!x-~!x-%!wE$=b!x-,!#ED+!x-%!#ED:l!#ED%NQ!#ED%!x-~!x-o!#EDO!x-Y!#ED,!x-~!x-%!wE$=y!x-+!#ED,!x-%!#ED:l!#ED%OQ!#ED%!x-~!x-n!#EDP!x-X!#ED-!x-~!x-%!wE$>9!x-,!#ED/9QA<!#ED,!,w@%!#ED3!s>'!#ED2!s>+!#ED1!s>+!#ED$GQ@hQ!2Z|$!s>%!#E+~!#E+DzQ7?!-tMN!#E+$=9Q=9!#E+|B4QB5O8!s-%!#?|;=4!#?|%PQ!#?|%u!|d~!|dg!#DW$!#?|Pz!|dT=:!#?|-=9!|d~!|d$!1jS$K!wE&!#?|-!x-&!#?|9=4!#?|%QQ!#?|%!x-~!x-o!#?|O!x-Y!#?|+!x-~!x-&!wE$=b!x-,!#?|'!x-&!#?|9=4!#?|%RQ!#?|%!x-~!x-o!#?|O!x-Y!#?|+!x-~!x-&!wE$=y!x-+!#?|+!x-&!#?|9=4!#?|%SQ!#?|%!x-~!x-n!#?|P!x-X!#?|,!x-~!x-&!wE$>9!x-,!#?|/:QA;!#?|+!-7|&!#?|2!s>+!#?|1!s>,!#?|$GQ@kQ!2X#$!s>%!#?d~!#?dC=BQ7?!/#,N!#?d%PQ=P!#?d}:QB;O8!s-%!#:\<K!#:\%T!#:\%==!|L~!|LhH!#:\S!wa+!|LNQ!#:\/P!|L~!|L$T!#:\%!wE%!#:\/!x-%!#:\:K!#:\%U!#:\%!x-~!x-p!#:\N!x-Z!#:\,!x-~!x-%!1z'$y!x-+!#:\,!x-%!#:\:K!#:\%!+8r$F!x-~!x-p!#:\O!x-Y!#:\-!x-~!x-%V!#:\%!x-+!#:\'!#:S+!-K:%!#:S3!s>'!#:S%GQ@nQ!2OY$!s>%!#:;~!#:;DYQ7?!/'oN!#:;%gQ=g!#:;}@QBAO8!s-%!#53<b!#53%W!#53&T!|'~!|'h_!#53TY!|'Uh!#53/g!|'~!|'$W!#53&T!#533!x-%!#53:b!#53%X!#53&!x-~!x-n!#53P!x-X!#53-!x-~!x-%X!#53&T!#531!1zA:Q@!4/i$@vQ@{!s/$!-Yo'kQ!-|'$5!s:,!228$>NO5!#6',!sN&!#6'&GQ@qQ!2Bc$!s>%!#5k~!#5kDpQ7?!/++N!#5k%~Q=~!#5k}FQBGO8!s-%!|c=y!|c&Y!|c'k!|c~!|chv!|cUp!|cT>0!|c0~!|c~!|c$Y!|c'k!#>p3GQ@rQ!23~$!|#$!{S~!{SF9QQ7?!-}pN!{S%>>Q>>!{S~JQBKO8O4Q@v!#3r$wQ@zQ7!7he+fPQ2:O2SCZ!7hb,SC!9h1'!sJ'8O2SC\Q1GQ2gO1SC]O3SC^!sL3=O2SC_!7i02C`!sN3FO2SCaQ1G!9Tv&>KO2O1SCbO3SCc!sU3IO2SCd!sU/XO2SCeO1SCfO3SCg!sX3ZO2SCh!sX/TO2SCiO1SCjO3SCk!sX3KO2SClQ1Gg03Q@SCmQCeQ!2#V&!tj$nO3SCo!s^3CO2SCpQ1GQCmQCi!sY1qO3SCr!sY3NO2SCsQ1G!2'Te!s%D>PO1!s$cSCtO1SCuO3SCv!uD3QO2SCwQ1GQ>ZO1SCxO3SCy!sL3VO2SCzQ1GQ5!sr${O3SC|!sL3!xE$}Q1GQ93O1SC~O3SD0!sI0TO2SD1!t=$[O1SD2O3SD3O2SD4O2SD5O2SD6O2SD7O2SD8O2SD9O2SD:O2SD;O2SD<O2SD=O2g03Q^SD>Q1=Q!{e$!1Hf+N!1Hf-D?g03R<SD@Q>\!/7?&1!|=+fLQ2:O!83\$=!|S,2SDAO6QC[Q!7pe+!:[i$!7pd+!}$,!~v$NQDA!ub'!sT+!sI+eQ1@fQ!tN$f0O6i2U1A!~E$UQ7GQC^QD=Q!uC&\!uC&D?Q!u'&!/9f$1QC]fLQ28!t}+C]O2SDBO6QC^!tw&C]!tq/C]!tk,B!tk&C]!s=$!t_'8!t_%!tZ-`QD<!tZ'_!tZ4=!v_-!#3+&fLQ2=!vc0!#3F'2SDCO6QC`!vg-!sC'!vk3!#3{+!u&'C!vo-!s\,!sQ0!u>'=!u>4cQD;!u>'a!u>4F!vr'bfLQ2F!vr,bO2SDDO6QCc!vr'b!vr0b!tn,!1Gx&Cb!s=$!tZ'F!tZ4gQD:!tZ'd!tZ4I!tZ'ffLQ2I!tZ,fO2SDEO6QCg!tZ'f!tZ0f!tZ,E!tZ'f!s=$!tZ'I!tZ4kQD9!tZ'h!tZ4Z!tZ'jfLQ2Z!tZ,jO2SDFO6QCk!tZ'j!tZ0j!tZ,F!tZ'j!s=$!tZ'Z!tZ4oQD8!tZ'l!tZ4K!tZ'nfLQ2K!tZ,nO2SDGO6QCo!tZ'n!tZ0n!tZ,!#;t&Cn!s=$!tZ'K!tZ4rQD7!tZ'p!tZ4C!tZ'qfLQ2C!tZ,qO2SDHO6QCr!tZ'q!tZ0q!tZ,H!tZ'q!s=$!tZ'C!tZ4vQD6!tZ's!tZ4N!}:+!#:O'1SDIfLQ2N!tg+DIO2O6!t?'sQDI!1OB'DI!to0u!to+!1Pq,DIQC!3b5&Ct!1Pq1DI!1Pq'CuO!1Pq5!sd$!uW,N!uW4yQD5!uW'w!uW4Q!w3'xfLQ2Q!w3,xO2SDJO6QCy!w3'x!uB0x!w3,J!ur'x!s=$!tZ'Q!tZ4|QD4!tZ'z!tZ4V!tZ'{fLQ2V!tZ,{O2SDKO6QC|!tZ'{!tZ0{!tZ,K!tZ'{!s=$!tZ'V!tZ3D0QD3!tZ'}!tZ4X!tZ'~fLQ2X!tZ,~O2SDLO6QD0!tZ'~!tZ0~!tZ,L!tZ'~!s=$!tZ'X!tZ0!tQ%D1!tQ4!/I@$1QD2fLQ2T!z,,2O2SDMO6QD!y}+2!tQ/D2!tQ,M!y='2!s=$!tQ'T!tQ/!#T#<w!#G3$xQ@y!/3a$fJf1g03S@f1Q2\Q2\Q4xf0O5O2i2V2Hr!tE$V!s+$0g03TKSDN!/3f,r!#T0%!s;0q!#c2%!s;0n!#v\%!s;0k!$7W%!s;0h!$Ur%!s;0e!$yU%!s;0b!%JX%!s;0_!%x{%!s;0\!&Tf%!s;0Y!'5q%!s;0V!'tD%!s;0S!+`7%!s;0P!,QJ%!s;0M!/-&$!s;/!/--+@Lg03UY!s@+O2QAI!#T3/3dQ?B!,]%-AK!,mT&LO2SDO!,mT&KO2SDPO6g03VeSDQQ2gQ2fQ2hQ!7'k$DOO1Q!1KI%!-M3$!-YL4BQ7L!#U1~!#U1/!#PS@sQ4oQ!83FM3dQ:=Q7V!#T3|!,_6$7LO2eQDOQDPO6O7O9QALQAPQ!w7/:DQ3]QANO1Q!1EQ$2!,?2$!w75I!w7~!w7Q!+nI$!w7RX!w7~!w7$:R!w7&!-~t&!w7$SQAW!w71[!w7$UO1Q!1?I$2!+WM$!w75O!w7~!w7Rf!w7Vo!w7~!w7%i!w7'!,Vs%!w7$YQA]!w71r!w7$[O1Q!18t$2!'u0$!w75U!w7~!w7R}!w7U;7!w7~!w7$;1!w7'!+j-%!w7$_QAc!w70;:!w7$aO1Q!11z$2!'@3$!w75[!w7~!w7Q!&oJ$!w7RN!w7~!w7%H!w7'!+&a%!w7$eQAi!w71Q!w7$gO1Q!1&[$2!&hV$!-nI6!w7~!w7Q\!w7Ve!w7~!w7%_!w7'!'H\%!w7$kQAo!w71h!w7$mO1Q!0zo$2gQ;!0zo6?g!w7~!w7R!#@4U;|!w7~!w7%v!w7'!&kw%!w7$qQAu!w70<0!w7$sO1Q!0r^$2gQ<!0r^6?m!w7~!w7Q!%Hc$!w7Q<D!w7~!w7$<>!w7'!&<Z%!w7$wQA{!w71G!w7$yO1Q!0j$$2gQ<!0j$6?s!w7~!w7RR!w7V[!w7~!w7%U!w7'!%j]%!w7$}QB2!w71^Q3]QB0O1Q!0`}$2gQ<!0`}6?y!w7~!w7Ri!w7Vr!w7~!w7%l!w7&!%F$&7O9!%#^%!w70u!w7$6O1Q!0WU$2gQ<!0WU6@0!w7~!w7Q!$R<$!w7Q=:!w7~!w7$=4!w7'!$~k%!w7$:QB>!w70==!w7$<O1Q!0M`$2gQ=!0M`6@6!w7~!w7RH!w7VQ!w7~!w7%K!w7'!$dv%!w7$@QBD!w71T!w7$BO1Q!0CF$2gQ=!0CF6@<!w7~!w7R_!w7Vh!w7~!w7%b!w7'!$PI%!w7$FQBH!w71kQ3]Q@AO1Q!09#$2g!09#8@@!w7~!w7Rv!w7U>0!w7~!w7%!#;'$!$AE+!w7$JQBL!w709N!w7$GO1Q!0-O$2g!0-O8@F!w7~!w7Q!$7'$!w7R?!w7~!w7$>9!w7'!$6i%7O9!#kG2i2W4HDT!3L1$Wi2X3HDT!s3$X!s9%!s2qi2Y3Hms!s3$Y!s+$Di2Z4__rc!s4$Z!vA$Yi2[4Hinv!s4$[!7hE$n211100001012!s/$0!2NY$Di2\3Hf!#m/$\!sSE]2H!;YZ$]!sRC!s+$!9`S%n20!sL-123000i2^1e!u-$^i2_4Hsok!s4$_i2`3Hfb!s3$`i2a3Hv!s3%ai2b5Hpin!uy%bi2c4Hsc!xe%ci2d4Hsc!wS%di2e3A0!sA%ei2f3U!y^&fi2g3U!yq&gi2h3U2!959$hi2i3U2!#we$ii2j3U2!8T0$ji2k3U2!9#'$ki2l3U2!t%%li2m3U2!tC%mi2n3U1!97#$ni2o3U1!97E$oi2p2U!s?%pi2q2U!s>%qi2r2U!sq%ri2s2U!xY%si2t3UPV!s3$ti2u3UHD!s3$ui2v2U!{2%vi2w4UPV!tf%wi2x4UHD!s4%xi2y2UO!s2$yi2z4UPB!t6%zi2{4UST!tP%{i2|4UST!sB%|i2}3US!s3%}i2~3US!sN%~i303MZmpB2130i311!{O$31i323MH!s>%2!s9'33MP!s9%3!s9'43MW!s9%4!s9'53_H9pB0135i363HG!yp$36i373_H!~O$37!yW7!zQ0383_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSC!sF+0!ss;;3_H4!ss$;!sSE<3_H3!sS$<!sSE=3_H2!sS$=!sSE>3_H1!sS$>!uwE?3_H!s3$3?!sSE@2_H!sR$@!sR?2!sR$A3Hfl!xv$Ai3B4RODP!s4$Bi3C4RODS!s4$C!s:%!s2%i3D3HIN!t0$Di3E4HOUT!s4$E!ulEF5Hstrm!sU$F!uAEG3HPB!sS$G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2RF!wB$Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2Cw!s2$Pi3Q3Hol!s}$Qi3R3Hao!s3$R!weES4Eout!sT$S!sTET3Ein!sS$T!ubEU2Lh!sR$U!sREV2L!v5%V!sREW2Lw!sR$W!{TEX4HGO!#6-$Xi3Y3HR!s3%Yi3Z2HC!sm$Z!s+$<i3[2MF!s2$[!tSC!sL$=!sLH!~JF\3HR!tY%\!sSC!wiC!sl$?!sLH@!x]E]2Zs!sR$]!sxHN!v/HO!sLHP!xJC!v{%i3^2MP!s2$^!w/E_2M!}`%_!tRH!#6xE`3Hpb!sS$`!syH@!syEa3Har!sS$a!sSEb3Hsc!sS$b!sS'1!{s<c4Elb!x?%ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#<'$fi3g3HR!|j%g!t/Eh2H!#8E$h!u>+0!u>;i3HDI!}}$ii3j2P!#<C$ji3k2P!#<|$ki3l3P1!s?%li3m3P1!t9$3mi3n4reg!uC%no").
Qed.

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> FRM m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x918)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) P1 P2. open_di HDI.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  run_gen ([(2, EVar 33%nat)]) 20%nat NoDirs
    [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44);
     RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)]
    NoPins [(35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
            (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
     bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
     bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] X.
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply FillWin6D_free.reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]; first [rewrite P1; reg1 HR Hfr | reg1 HR Hfr].
Qed.

End Walk.
End FXG.
