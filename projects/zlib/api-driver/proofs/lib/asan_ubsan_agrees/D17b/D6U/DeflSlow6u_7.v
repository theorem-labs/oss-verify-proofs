                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_1 DeflSlow6u_2 DeflSlow6u_3 DeflSlow6u_4 DeflSlow6u_5 DeflSlow6u_6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6u_7 () := KReplay.lz_vm "#%%ZC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC:!spZ4D17b3D6U9DeflKit6u7DI_init!sze<DeflBlkApi6u=DSLOW_FRAME6u!t'r:!t''!t$g!v%,2DI!zC83and00!x,_7BitsLib2BR!u#e6Segs6u8s6u_segs!uypFdC56Stdlib6ZArith6BinInt1Z3mul!t:\8ZlibSpec6zmodel!x>$ateState>ds_lit_bufsize!uGpRZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#6M>0!w^~_!y]`!t-@<ds_hash!t1$!#:R9x!#:l39Datatypes6option00I!#:tZ6CatSim6msteps!#;egmkst!#4Gk7s6u_romC<!#8CgSlow6u_73FXG4Walk3FRM!#9Gi!t&&13LOC!syr5HREGS!xu<4bool!#9K`9!#>R$Tac6reg_inK!t;<list!#@N3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#:E<sub!#=Bf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#5=k9TreeM!s0$tree_len!t{i9dsl_pendA!yXf6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#Dx7notK!#8hB!|vg5cell!x+i8p!#@v%!u/<3na!#3d>!sE$1!zel6ZIface7arr_len!s~xge!~Vi6p!#CJ$!srjhea!{_aZ!#4>&z!#4>q6p_strm!tkh9zsl_inpu!#QJr:zsl_outA!#PEp6RZmisc!syo3CST!usr5rod!unq3GDo!#5<75proj1!t9e:TreesRod6uAtrees_rod_clear!#VQs;got6u!t'%!uK=2!#3tr3arr!#Knx8cs!|S&!#A_;ad!#UC<6of_natC!#:K;length!u2y:cs_out_!#R]{<cs_avai!~m$!uz<2le!#aG?1!y?86eq_ind!|xo<region_facts!x>=pow!uB>t!#7Cg6zp!#G<c!sr'5zp_in!sq`!#3$&@!#DD$_rod_apart!#4+o3!#bGg!sw-9trod_ok6u!ww34Znat5Nat2Z9is_nonneg!xD<>pow_po!sN'!#W57!#ho$0!sj<:pow!sf&!#iW72eq01!#Nl;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v{$!#Y8=!#Qd$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#W>=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#X^A1!sxA=!sx0C!zN<4find!vDE!vgF7!#bm8or!#\V`!#6c'5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@!#`J'_1_free6wf_lbs!#3l?3!sD@!|SF5!u&k2!u&$4hide!syq6hidd!#Sl]!#@\59dsh_flush!s|o8!#>@%i!|x6;ZifyClasses;rew_iff_rev!#CF2Peano2lt!siB5mkrelI!#X>?0!#=o=6inj_lt!#6?H5!#HQ;3fs!#Hn,5Lists7ListDef3nth!xwe!#M3%!xw$3ZRF!tY=snd!$%8@;bv_unsigned!#Nyq6zrh_S8!#L9<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!#z}d9u64_rang!$,0o8apart_ij!#8|59SatDivModCZ_mod!#Mv%!#O5&!#A,]:FillWinMem5!#RG$!#84o:zr_!#Vk$sK!#9Q96Forall02I!u=^6!#zZ$8sideco!$5ub!st+c_deno!#WD_!#|D+3mkE!#;8<app!t5i6NoVa!#qb]!#F<73dfF!{S\!#^y??ds_dyn_ltree_fc!t4~yn_d!t4'!x@iF0'K!zto1K!$Gw?5Instr;branch_!sX&!~[_!$CL+4e!#SA$!sto!uDU!tNq;!#U?E7!#G\H1!#Ri75False!#3r`!$Gp-ed!#5{B1!#5,e9scs!#5-n=!tj%_of_rev!#a&73and!#iU98!#iU$_rC3!#If$7tactics<f_equal_help!#RYD4!yQp3!v9i7pins_okI!tjo!z,lvv!u\i8vb_goal!$2Yl;LmatchModel8wb!#BKa!t+@p!t+'!vsi3vf1!vtjf!vt'!zIirg!su$!#BDe6!#CX$00K!srm!#5/f7flat_ok!sqf6sok_ok!$]v:?!s<2>Riscv!sE+8store!tXb!x%,>symex_!s{'I!#\T8e!#[jEe!#\xA7!#]c%!sMB9and_morph!#7y8!#^M$fl!smB6mkapp2!sLB3in!#M%68ZifyInst7Inj_Z_Z!#_KDapp!#Zs<to_na!#;Xi8!|z&!}qj;!xn&oun!#^&j!$J4&4dsCu!}}f9sym_state!#Ehq8!$%h?3!#4|fsentry!#4|h!sr&1I!vqp!#R'f3run!zMj!uZ$!ti%!$YH=N00!#fA@5bv_eq!#8Ffregs!#8Fj_reg!#<ajchang!$J:`!st-sr_pi!$Lq`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#LKd!vF+_log!#ag[7CatExec6wbytes!#?3J6BvBase=Z_to_le_!sc%!#bHm9DI_st_top!uQdD!$<e$_!tz0!$1m9x!#Cka!$PX$4cell!snf@cell_write_other!#h;qB!t--same_at!#W5E6!#@/;4lxor!#SH;tra!~xh6s!$P{c!#4`+:!$a=$_!$^?a!ww'!s7$_out_!|^&!sze>!sz,ref!ymhsub_franges_here".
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6u_7 ()) [] "#<?1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g0087p,3ROMp,3memp,1Sp,1pp,2zpp,2ds!tx'!sX$!tB$g009KS1Lg00:hS1Mp,2HHO<g00<BS1N!suC2spQ1LQ1!sI+!s+%2dsO<S1Of0Q1Og00=QS1Pg00=lg00?3S1Q!v5'!s%+1!y:71!s/11!ve+RO1S1SO1S1TO1S1UO1!s$'S1VO1S1W!s8,!s<%X!t@71Q!sO5Y!ti:1Q1V!sR1O1S1Zg00@E!v9=O6S1[!v^1g00ATS1\g00B1S1]!vM%1!tE$!{t$^O2S1_!vj/;S1`Q!v`$CV!wYXg00DeS1a!t:&g00FES1b!s5,GcS1c!s5,IAS1d!s5&O?S1eQ1PQ1?g00J_S1fg00K=S1g!u1+!s0'O3S1h!sR%Q!sM$L]S1i!sM+i!sM-j!sJ%Q!uw-]!sE-kO2S1lO2S1mO2S1ng00N@S1oQ1>!s%$o!~k%NZS1pQ!#3k%8!wZ%qO1S1rpB1000S1sQ1s!vZ%O<S1tQ1Qg00PES1up,2fxf9!|v$<!xd4!xj2!zI/9!xp/v!y'3O1S1wQ1EO3S1x!wE+QLS1yO5Q!tE'1!tE71!s%1!t%8z!t%&{f0Q1yO5S1|O3!w9$!}dMf0f0!}\+}!v<%R]S1~f0f9O2!s7%T9S20!s[$f0O2S21!s=%ULS22!t+%!#3S'spf1O4S2!tV%6Q15O1S24!yH%VaS25g00WAS26f0g00XNS27Q24!#58&J!uI%28Q!s=0B!x@$S29!sE&:!sE41!|@%2;O1S2<!sM&=!sM1D!s=&>!s=1I!s=&?!s{42Q1RO1S2@O1!sJ$!sG4S!s?;2Q!tX%AO1S2B!t/&C!u+6!sM%DO1S2E!sM&F!tV7CO1S2GO1S2H!sM&I!uz7C!y0$2!ve'K!sq7HO1S2LO1S2M!sM&N!sq7!sM$OO1S2P!sM&Q!u]7@O1S2!vD$S!sM&T!u]7@!tg%U!sJ&V!sJ4TO1S2W!sE&X!t_7S!si%Y!sJ&Zg00XnS2[Q24O1O3!s$CS2\O2g00YNS2]O3S2^!#<P,f1O2S2_Q1@f;f1O2O3!#3;$i201rpB1120g00YnS2`Q27g00[;S2aQ1fQ1fO2S2bg00[[S2c!s9%g00\;S2d!|w&!w>%!xX$eO1S2!sY$gQ2fO4Q2[Q2bO1S2hO3S2i!}i%f0O3S2jO2!s$,i211MpB0121O2i221R!s3$2O2f0Q1`Q1n!}$$eQ1mQ!#5r/!#5L%Q1tQ1Q!#3{'=Q!#4@&Q!#4;$!#3A&}!s+$~f0f=!~]$Q!~L$Q!~/%24Q!vU+!vL%?!vL/!vG%Q!u/1!u&'!t}/!tt%PQ1hQ1l!t}GA!t}EA!t}GC!t}X!tt%PQ1jQ1k!t}GE!t}EE!t}GG!t}XjQ1kg00\X!ta$XQ1YQ1ZQ!#?c2Q!#??/f=O<!#7|$]c!s]/!#993dsO8S2k!sR%_4Q1Q!sI/2dsO4S2l!sE%`DS2m!#=j'Pg00aa!sW/p!sW+!z{$2`!ts-3memO3S2o!s_%c0S2p!t8,g00d:O3S2q!s_$p!#<K'eHS2rp,1pO1Q1_O3S2s!#>]$f[S2t!v{$r!|r+1g00g4S2uQ1qO1S2vO3O1Q!sM21O1Q!s@%S2w!~t'31x!wU$3S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!xU&kQ2~!yPGJ!yPEJ!yPGL!yPW!tt&PQ2lQ2}!t}GN!t}EN!t}GP!t}X!tt%PQ!y{,2|!u+GR!u+ER!u+GT!u+X!t{0PQ2nQ2{!u+GV!u+EV!u+GX!u+X!tt%PQ2oQ2z!t}GZ!t}EZ!t}G\!t}X!tt%PQ2qQ2y!t}G^!t}E^!t}G`!t}X!tt%PQ2sQ2x!t}Gb!t}Eb!t}Gd!t}XsQ2!zN$e!#7C$gVS30!#8#'g00h_S31!#7+&!#WK$g00imS32g00jLS3!s8%jkS34Q1fQ!#QF'O2S35g00lCS36!s@47O7S38Q1PQ!t>1m[S39!t>'JQ32!s%$!#Ux$3:Q!t2&b!sp-;Q!t,&!s;/<O7S3=!t,5ngS3>!t,-!sx+c!sc-?!sx'!s;/@O7S3A!vD$103!sz-11DS3B!sz%!#NW%1SQ!#Sp+6S3C!s]%2P!#;y,2zp!sK-4S3D!sK%3_!sH93S3E!sH%59!#V,W!sr-<S3Fg016L!s7$!w_,!vb,!ur,!s]-5S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!{VGg!{VEg!{VGi!{VW38Q3M!y,$=Q3L!t}Gk!t}Ek!t}Gm!t}X!tt%PQ3AQ3K!t}Go!t}Eo!t}Gq!t}X!tt%PQ3CQ3J!t}Gs!t}Es!t}Gu!t}X!tt%PQ3DQ3I!t}Gw!t}Ew!t}Gy!t}X!tt%PQ3EQ3H!t}G{!t}E{!t}G}!t}X!tt%PQ3FQ3G!t}Fp+01@!u$D!sL$!u'Fp+01B!u-XF!#6e$7\S3N!tZ%O1Q1P!#6s-!s7$Q2`g0191!#7$?!#6=,8!#74-O3S3O!sk$!#L`%Q!#Vb'LO2Q1LO3S3PQ2xO2S3QO2S3RO2S3S!viMD!viHD!viJF!viT!sQ%f0Q!vd-3S!vg53R!uJMH!uJHH!uJJJ!uJ\!u951PQ3OQ3Q!uBML!uBHL!uBJN!wf^!u-$1PQ!z-$!u7MP!u7HP!u7JR!u7^!u-&g01:Ag01:\S3T!wc'g01<;S3U!s6'f>O3Q!sE0=V!s6-Q!sP-?O3!s5/2!v9$!#om%Q35Q1\Q1J!#p6,2S3VO3S3W!sL-;!#pV/3X!sA-?!#pJ/3Y!sA%g01>1g01?E!#3A,1S3ZQ3ZO3S3[!sh+g01@dS3\g01AAS3]g01AaS3^!sA%BA!sf/O2S3_O1S3`g01Cb!t%1aO2S3bQ3bO3S3c!#5T$EES3dg01EaS3eQ!sI%fQ3dQ3`Q3`O2S3gO2S3hO2S3iO2S3jO2S3kO2S3l!yVJW!yVHW!yVJY!#8:WWQ3lQ1PQ3XQ3k!u-J[!u-H[!u-J]!u-X!t}%PQ3YQ3j!u-J_!u-H_!u-Ja!u-X!t}%PQ3[Q3i!u-Jc!u-Hc!u-Je!u-X!t}%PQ3cQ3h!u-Jg!u-Hg!u-J!#L]X!t}%PQ3fQ3g!u-Jk!u-Hk!u-J!#LfXfQ3gg01F?S3m!#6l&f!#Tz-Q!#W<2!#U~&f0Q37O7i241z!sx$4ftQ3VfEO6!sfHQ3V!sg$Q!tG&;!tG4!#WE-:f0Q3<O7!t8&q!#8<+fB!t?3!s^0!sO,!sf$!t<'?!t<4>!t<3@!t<+n!#97+f?!t<3!#X40!$'6+3@O7g01F[!$2tR!#VP&2HHO<!xx$PQ3dQ1L!$4V$2Q3!#F?$g01H4S3nQ1J!#x>&!s%/!#Zi%oO1S3pO1S3qO1S3rO1S3sO2S3tO2S3uO2S3v!t3,3ep,1SO2S3w!s5$\!#YZ$!$1J:2Q2OO1S3x!$&H33yO2S3zQ!t5%{O2S3|!t5%g01HQS3}Q3e!y2+O2S3~!t?%!yF,3VO2S40!si$O2S41!tu/!xT+O2S42!sa'9!sa03!sa+4!sa1>!sa,5!sa'!x5+!#?R$!#>o'!sf$6!sp+7!sp0!#pF&O2S48!sp&!#pZ-2S49!uy%4:O2S4;!tV1B!sd,<!tV'B!|<-!w:-!x6$4=!vz$4>!s,%?O2S4@!ti+A!t'/g01HmS4B!z#$O1O!vA'!s8+Q3bO2!sb+C!s_/J9S4D!s_-}!s_$!s8'!#`W%3ZO2S4E!sj-FO2S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4M!#4z$3vQ4M!#5{H23!#5{F23!#5{H25!#5{W!t}%PQ3|Q4L!u-J7!u-H7!u-J9!u-X!t}%PQ41Q4K!u-J;!u-H;!u-J=!u-W!t}&PQ44Q4J!u-J?!u-H?!u-JA!u-X!t}%PQ47Q4I!u-JC!u-HC!u-JE!u-X!t}%PQ4;Q4H!u-JG!u-HG!u-JI!u-X!t}%PQ4AQ4!#SSI2K!u-HK!u-JM!u-X!t}%PQ4CQ4F!u-JO!u-HO!u-JQ!u-XCQ4Fg01KDS4Ng01LZS4O!$-L/Q3yg01MkS4Pfnp+01bg01OBQ3_O1S4Q!#;>&`O2S4Rg01OgS4SQ1JQ3sO2S4TQ!#>U$1JO2S4U!sU's!#9{%eQ3tO!#W4%S4V!s/'W!sN&!s\%Xg01POS4Yg01PkS4Z!t,%f1O3pB0000i252Ha!uM$5S4[Q4XQ4Y!t9'!t-+!v2$5S4\f1g01QOS4]g01Qig01RO!t<'O2Q4UeS4^O1S4_Q4Vp-0Q1fQ2[g01S0S4`O1g01S\S4aQ!s3&T<S4bQ1ff1O2S4cg01TZS4dQ1f!sE$U8S4eg01U\S4f!s;'VGS4gg01VfS4hQ4hg01WFS4ig01WfS4jQ!sQ&Q4gQ!sG$Q!sB$XJS4k!sB;nS4l!#Wg$YYS4!#G;$eO2S4ng01Z<S4og01ZcS4pQ1fQ13O2S4qO4g01[FS4rO7S4sg01[fS4t!t27f3O6S4uO7Q2uQ4hO1Q4sO8g01\J!sU,iO2S4vg01\lf0f2Q4]Q25g01]^S4wO2S4xQ1?!s9%^>f0f!w8$wO3dg01^j!u&%f1O3O4S4yi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xx$9i2:4__p!s4%:S4z!x9&!#AM&f0O2f!#A}&ef1!y>09!s+$:S4{f0Q3{p,1SfNO3i2;7__arith!tA$;i2<7__sat13!s7$<i2=!s7&2!s7$=!s='>4cstr!s4$>Q4QQ4RQ4TQ4WQ4[Q4\Q!|C%1B!$@p$4|O2S4}Q!|@+4|!|@,nQ1J!s7$S4~!|K+50!s/'1!{f&!|6%4|!|6,!|0&52!|00!sk,!|0&53Q4_Q50f4Q!{n$54!{n/!{\$Q!{d&Q4cQ!{P&Q4e!yK7Q!{29Q4uQ!{09Q!{''_IS55Q1fQ4qQ!{4&yO2O3S56Q!{1$_lS57!sG$!sD$1JO2S58Q10Q3rO1O3S59O4Q4rO7O7S5:!zt,!tF>Q!t'$Q!s~%58Q1<O3S5;!sn'8Q4vQ4y!zN%!zB%!z9%!z1%!z%%!y~+f1!#Hq$f0!u1$!#G}&5!#J8%f1!s=%!wG2!z9&f0Q3w!z6$QO3!z''?!yr&5!s7$?!yr%!y~1@!sI&4!s7$@!sO->O:!#Nk$`OS5=!tR$zg01`iS5>Q4OO1O2Q!s>$g01b4S5?!s;$!#PL$!sT$y!#3V$5@O2!sQ'!si%c?S5A!si0Q3\Q!s9&!#Lf+2RO1S5BO1O1S5CO2S5D!t+&!sy%O2Q4NQ!#9w,!#N8-Q4Pfo!#_r$!|L6_Q4VQ4zQ!}f$4:!s_+f?!v['!vJ5!v3%g01dM!#Tf%3HWF!#L>%d!#X''!$Y=+!}8$!$YV+!#TV+9O1S5EO2S5F!u<%!to5}Q51Q52Q53!~I&5EO2!~>,!s4$!~>%5F!~3,G!s/%!~005E!~03!~,0!se,!~,%!~&$GQ54Q50f7!~0$!~,,!~05g01eb!|c$bQ1ff2O2f1g01f@S5H!|B$O4S5I!~S[!#9N84O6!}KB!~f&g01f^!s1$!#:a$!$g-%2S5J!~c'^O2S5KO3O3S5L!~%$!~c,!~`J!s]%!~RKi2A4__x!#B4$A!~`1!~c$2!~c+1\f1!tp$!~j+!~g+1\f2!sA'!~n8A!~t+48!zB-!{N+FO4!#3'&B!~`&!tu%B!~`-!{e5!~~&i2C!s[&!uX%C!sa->i2D1H!s1$DO:Q1P!~@&49Q!#3>1Q!#39%!#Y;,!|W$_!#3>%M!#3>,49Q!#3925D!s_/!sT%O2g01gAS5N!tG,3z!#3Y&!#^[-!#]^-!s%'2D!#]\2!#]f,5O!tH+!#^L;1!s50!su%S5P!sx;Q!#4}/!t}-X!#5n-1XQ!#5T$R!#5T1S5Sf1!uh$hTS5TQ5SO1Q!up/49Q!u+-5Q!vN5!sO,!tB-5R!vw7S5Uf!s6$TQ5U!~W$ii!#c_c3dQ3e!$qw'2S5VQ3d!s6'!w-$4O1S5WO2S5XO2p+02H!$A8$!$8n&!#MQGY!#MQGY!#MQI[!#Z%W!$:mRp+02]!u-H]!u-J_!u-X!$:vRp+02a!u-Ha!u-Jc!u-X!$;#Rp+02e!u-He!u-Jg!u-X!$;0Rp+02i!u-Hi!u-Jk!u-X!$;9Rp+02m!u-Hm!u-Jo!u-X!$;BU31!u-G31!u-I33!u-XF!u'$!$7W/!u6L5!u6H5!u6J7!u6T!sQ%f!$9gn39!uJH9!uJJ;!uJ\!$9ge3=!uBH=!uBJ?!wf^!$9gX3A!u7HA!u7JC!u7^!$9g+k?S5Y!#@@]Q3:g01lTS5Zg01m?S5[Q3:!$XF&!s%/:O1S5\O1S5]O1S5^O1S5_O1S5`O1S5a!#P#%JQ29O2S5bg01mWS5cg01n<S5dQ1fQ5[Q3]Q3}g01n[S5eQ3:Q1JQ4]!#Wa&Q5aQ29!s7&!so%fO<!#RJ;!#Z#2!#N\%!#NW+!#LQ?8g01o=S5g!#MM%!t>%h!#La%!#L_:Q5bf0!#K+$!#Jm9>O4O>!$m`,1odS5i!#Lz$g020AS5jQ2b!w@$20]Q1L!wz%2sp!x#1O6S5kQ!$xX&Q3eQ3eO4S5lO4S5mO3g021oS5n!sF&5mO3O3Q1!$\e$d!$#X'g022LS5oQ1<f0O2S5p!wr%5pQ40O2O2S5qf4f1f2f1!sG%rO2i2E2Hx!z8$E!s+$!t#$5qQ2w!zj$E!s+$3Q!z;a5\Q5ZQ5[!s/$!yY'B!$'n,5s!w]&tQ5cQ!y\1Q5e!s^$s!yF&5s!yW+!yL}!yA%!t9%gQ!yDFt!yDPQ!y?'Q!y:%5\Q5kQ!x`%uO3Q!x[,u!x[2!$+R&!xL/3!xL%vf6f1Q5r!#3P%!x>/v!x>r]!x>']!x>,^!x1&w!x1:]Q1^!~b'^!x1~!x1'5K!x%Jw!x%a]!x%,x!x%0x!x%2>!x%66!x%%yf8!x%;y!x%r_!x%'_!}A0RO1S5z!x1&{!x1:_Q5z!}<'z!}<~!}<2zO2S5|!x<J{!x<a_!x<,}!x<0}!x<2B!x<6@!x<%~f:!x<;~!x<2g0236Q1L!x;/!#8o3p,2HLO8Q1!$NM$24LS60p,1S!wu%61Q3eO3g024l!sqK3}!$;3'g026B!s^P!$7a,g027[!u6PQ60!v[,!u6%2!u6'94!tVQ!#[0+g02:K!scQ!$8l,g02;`!u<U!$A2+O2S63!u<'=7!sqU9!sq04!sq'>N!sqK5=!uM'!$:Z,!t-%4E!su$!u]$?c!vCLdQ1J!$>k,g02A9!scR9!sc-BO!scL~g02CdS65!#Gi%VQ1KO2S66!$d>$!#lj%oQ1<Q66O2S67!}9%67Q4~O2O2Q!sa+W!%=h%29!%Q{+29!%R[%S68!sx68O2S69!sx&9!sx4X!sx'<!sx-<!sx+:!sx6:O2S6;!sx&;!sx4Y!sx'B!sx-B!sx+<!sx6<O2S6=!sx&=!sx4Z!sx'E!sx-E!sx+>!sx6>O2S6?!sx&?!sx4[!sx'H!sx-H!sx+@!sx6@O2S6A!sx&A!sx4\!sx'!%W=,2!%W=&S6B!sx6BO2S6C!sx&C!sx4]!sx'M!sx-M!sx+D!sx6DO2S6!#t=%6E!sx4^!sx'P!sx-P!sx+F!sx6FO2S6G!sx&G!sx4_!sx'S!sx-S!sx+H!sx6HO2S6I!sx&I!sx4`!sx'U!sx-U!sx+J!sx6JO2S6K!sx&K!sx4a!sx'W!sx-W!sx+L!sx6LO2S6M!sx&M!sx4b!sx'Y!sx-Y!sx+N!sx6NO2S6O!sx&O!sx&g02E0!#Rd_3!$T-'!#A<$!s7,!t9%3e!#{R&O2S6P!#A>833Q3e!#A>%3eO!%+j'!#|5'!#Fd%!so,Q!#AX&g02FES6R!#8@2SQ42Q4X!uz&64O!#ul+000S6TQ6R!#;}2UQ!$MN%e!s7&V!se'2!se3WQ6R!#>o,XQ3wQ!sU,1!sU3Y!#}f;6R!#;=2ZQ45!u0-3!sr3[f2!$0%$6\Q50f5!s3&]!#DKdnQ!#U&'!w1-^!#DPB6P!#DP&i2F!#xX$3!$4-$Fi2G!s7&!sH%Gi2H!s7%28!s7$Hi2I!s7&9!s7$I!sN'J!s_&1!s7$J!sv'K!s=&!$&w$Ki2L!s7&!#z`$Li2M!s7&!$-e$M!#Ez&!z^'!$[t&2Q5aO1S6_O!#I%'3O1Q2<O2S6`!zf:!zU26QQ6_Q2<!#Yo&<O2!#I0'6SQ6TQ6UQ6WQ6XQ!xq?ZQ6[Q!x<$Q!x5f6^!x5,!t`$!x,C`!#IW/F!wG%!wd%!wY/!wN/!wC%!w8%!w,1O@g02G6!#It%33g02HC!#ZI?6aQ5lO4!sX'!w%&!s<&O2g02I\S6bg02J=S6cg02KKS6d!%70,2LWS6ep+03dg02Ma!up$7Q1f!}X%7!s6$g!s9'!#yE%2[!v_$!%VX%6fg02N>S6gO3S6hg02OKS6i!%5y-!%e$+2P]S6j!s5,RCS6k!s5&O4S6lg02SiS6mO4S6nO3S6og02U3S6pQ2]g02VAg02W3S6q!#ag6!s%U6_O1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:g02XAS7;Q3e!ur$7<Q27Q6cQ!ua'YOg02ZAQ5sQ7:O2S7=Q!sT->Q2[Q6cO1O3S7?!|Hf!$>dX!#5lEq!|U'!$1}%g02[O!stVqg02\3S7@Q4n!$2C&6!$2EBQ1f!#<:$f0!#KK&f!#QZ'\Z!#8n-pB1129f0p,1SfTO2!~8k!%SZ&fg02]7S7AQ6n!x@$Q!s1&!xC&2S7BO3O1eQ!}Y-!sG$<O4eQ6b!y3$oQ!xi,fI!#Mm%!so&=O2Q7BO3!sh5>O4eg02^A!sj%O2O6O6g02^bS7C!sQ0!zB%7<Q7?O3O4S7DeQ7Dg02_o!sb$!t#/ep+03eQ6hQ6lQ!}j$7!%g6%6c!tu$!sr'!zi+O3S7Ff0O4Q!tE/7EQ7FO4S7GeQ7Gg02aCS7H!#n|%!#C=$fQ2>O2S7IQ!%zI-P!sJ3?O2S7J!%z'1S7K!sQ68O2S7LQ1GQ3\Q!%bo$2S7MO1S7NO3S7OQ4YO2S7PO2!u]%7HQ7KQ7Pp+03d!s4$OQ4Yg02a^S7Q!t&$!%z_&!s3$?Q1=f0Q7NO3i2N1b!zO$Ng02b<Q1f!sV%!sY'Q7M!#C0&=!zL%Q1G!$?x'!~5~!}$AQ7@!$=[$g02bYS7RQ!$IN-!vP%SO3S7TQ!s-%U!#;yA!}K,!}A%0!wC$df0!ss&V!s-&WO3!}E,!vq$!}Dl!tG$!w;'O3eO8Q7Lp+03cO6Q1EO4O4O4!yF,!z0$!|o$!{T$f!{T0X!}~$!zJ1!z=$Q7AQ7XQ!#:D'!#8B$YO1S7ZO1S7[!s\4L!s\+g02c<S7\Q6qQ!sY%]Q7;Q2f!#3&$^!sa&4YO2O2O2S7_eQ7_eg02dJQ7X!{E&7Q2a!x#%eXS7`O2S7a!#r7%7`Q1DQ7:O4Q27Q!s=0IQ7[!s=6JQ7^!%ku$7a!#>7'7bO3S7ceQ7cQ7!$+%$wQ3}p!$tV6!s%~!s%c2eO1S7d!$>J%7e!$>W,7f!$>n6!s$mS7gO1S7hO2S7!$2s%!#Q2'2gO2S7jQ3}Q2gQ!sJ%kO2S7!%kS$PQ5V!w3$!#Br%5zO2S7mO2S7n!#4g%oO2Q7HQ3wQ7i!#3Oe!$Nd&!$YL$p+01m!$Nb/!}La!tnd!$X7[!$V`J4q!#J;+!wU%p!$V]V5<Q3}f1!si$!#?^-!s+$!$V<+!v~rO4Q7HQ7lQ7o!s/$jQ7k!w:~!w:C!$Pv:!#q7D!$Ii4!$|y$!|a,qO2S7rQ4o!#EP+S7sQ4uO7S7t!xZJnQ4oQ7T!$\-XQ3dQ7qf0O2S7uf1O2S7v!~4'df1!#;%%w!xn;u!#OS$+021!|o~!|o~!|o2!$b$XQ4q!$U]/S7xO7S7y!x/I7TQ5gQ!}XY!$a7%f!%-n$S7zO2S7{Q3}Q7w!}m>dQ7q!#@:$2S7|!x2w!}{&nQ4YQ7HQ5VQ7m!#8#m5X!#c7'+01O!z:~!z:~!z:o!#~1%W!#[O'!$\yJ!#8y$5|!z<a!tG$2!#8|$5z!z5:5V!w{zO4!#G30!#?~%g02ffS7}!#G5%g!#G5/~Q79O2S80!#aO$80!|=$!#@g17}Q7~Q7YO2S8!#i`%81!sO>ZO2S8!v#%Q82!v$$O2!#F|+83eQ8!tf$h0Q7~!#Fw%5!y,$2S84Q2!#bm&79Q7hO4S85Q27Q!s@0Y!s@&6!s@4ZQ5zO4S87Q2[Q84O1S88!#F~%8!ub$:eQ8:Q7H!#8I+3eQ!#^=8Q!#^8'Q!#^3'Q33f0O6S8!#w:%8;Q1BQ7dO1S8<!uW%=!$0;%1P!t2\!%Cn&O6S8>!t7&>!t7$fO1S8?!t7%@!t7%S8A!t:_:!t5%B!t5&BQ!t,'C!t,'D!t,^5\!t,%!#v#%8E!t,+F!t,'G!#F~$8HO2S8IO2!#Lt$i?!t2,f0O2Q8=e!$/3%7HQ8AQ8I!sO%j]S8J!tT,!sR%@!sR/DQ8!x]$8J!tq,!sM%C!sM/GQ4Y!sM'k!sM0F!sM'!|p'!|r&f!|u/l;S8K!|u&i!|u/8L!yK%3S8!#u=%8MQ!yC%!y@98KQ8L!xs-3S8N!s_&N!v]&!s_@:!sZ%!#uX%8O!sZF!wm$3S8P!sZ&P!sZ1!}t'O2S8QeQ8Qeg02mF!ud&h!ud-!}G333Q8<!s=6!#ir%8?!sB6:!s=85\!s=%!~-'O3O2S8ReQ8RQ7Hg02nUS8S!#];+8LQ2cg02ocS8TQ25g030oS8UQ7]Q29Q2fO3S8VQ2]O4S8WO4S8XQ1PQ!si4Q!sd$Q!s_%!#FM-3p!#FC'8Y!sv&ZQ4wO4S8[O4S8\!svE4?Q8YO3S8]!s_&^O4S8_!tWLU!tM%`Q4?O3S8a!sl&bO4S8c!slE5CQ8`O3S8d!s_&eO4S8f!u~N2L!uy'gQ5CO3S8h!sq&iO4S8j!sqOGO1S8k!st%lQ8gO3S8m!st&nO4S8o!stOA!tg'pQ8lO3S8q!sq&rO4S8s!wbF|Q8pO3S8t!s_&uO4S8v!tRH4>O1S8wQ4|O3S8x!sg&yO4S8z!sgH5BO1S8{Q8wO3S8|!sg&}O4S8~!sgH8kO1S90Q8{O3S91!sg%92O4S93!veI:O1S94Q90O3S95!sg&6O4S97!sgE2SQ94O3S98!s_&9O4S9:!zQFEQ2SO3S9;!s_&<O4S9=!t@F9Q5EO3S9>!s_&?O4S9@!#9S$9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9N!#Z<%dQ3e!#hP&9O2S9OO2S9!#PR$!$-<$S9Q!#Gh~!#GhA!#S9P!$~0$7TQ5hO3S9R!#N{&9S!#G'HS9T!tx&!#S9'3\Q7w!v:&UO2S9V!#G/4S9W!#S@03O3S9X!#G2jS9Y!wH~!wHD!#RRJU!%%7/S9Z!#K?O7{!w7$!w4%f!%$^%S9[!#K=7!#R?,!w1$\!w1k!#A@$!xh,AQ8LQ7]O2S9]!xs&^O2S9_!t{&9]!t{/`O2eg032;S9aQ8LQ8VO2eQ25p-0Q5n!~='WO3g033FS9b!~_05i!sH-S9cO4Q!sm%9cO2n010!s#$20101eQ8XeQ7HQ8\Q9N!#iu&!~&-8YO2S9dO2Q9QO!%3a&!#=m$2S9eQ!%AC%34PS9f!tT,1GQ9dO1S9gQ5aO4Q4wO3S9h!#rh~!#rh&!#SGO7sQ7xO7S9i!zZ,!#`bV!#3;0!#Sw$!vY%jO3S9k!{2+lQ9Z!#SPD!#E`%7uQ7zO2S9m!yc1w!t&&nO2S9oQ9[!#S[0!#sr%!{;%2S9p!{;kQ7HQ9eQ9h!$4O~!$4OF9jQ4oQ7S!$4GB9e!$4Glg035PS9q!{K,9dQ5a!#:q~!#:qL9l!#:6Jr!#:6+9o!#9x6sQ!#9gl!#9d~!#9di!}k%9k!#>$%t!%<'O!vs'u!#9r29nQ29!%GB;S9vQ!#9alQ5Zg036eS9w!#PN'!$a}$!%D3+!#9h$x!$?z+9wQ3]Q3dg037?!s]+!$?|,!$a~3!$?t~!$?tB4o!$bEE9x!$?lnS9y!$b8+9d!$b2-3\Q9dQ3]!$D,$9zO2S9{O2!%8]$Mf1g037aS9|!sc-oQ1<f1O2S9}O2S9~Q3}Q9}Q9{O2S:0!#<G$!s<+!t-%29!#VX%:1g038HS:2Q9~Q:0!sO31ff!%Go$3Q29O1S:3O2S:4O2g0391S:5Q9~O1Q5!$t{'}!sY/!s4$Q1fQ:5Q3}!$t5$O1i2O1y!sH$O!sN%S:6!u#$}!$1U%!u>$:7Q9{Q:4g039OS:8!sp&!s%/3\!t;/!s19!sJ$Q1f!t%%g03:!}J$!s1%XQ3\!td&4O2i2P1m!s]$Pi2Q1n!s1$QS:9Q9!w/$!tk&dO2Q9zQ:3g03;<!{Y&!t_&]Q3]!tW:5!sg'3]f0O!$~=&3!{r-S::OBO<O6f0O4Q:1!#@]h!#575!%Kj\!#;~?k!|Y$J!|Y+!#5p?JQ5gQ9t!#mK5!tIV!$62'7rO3S:;!tWT!#7O$:;!sg$!tb+S:<!#7KGA!xp'P!#J<&V!#A{$:=f1!#n\&3\Q:=!#6&$:>O2!#Fn'2df1Q7qO2S:?f!#o2%2!sT$?!s=$!}]%@!#873Af0!~Y&>O2p,2spf<O3S:A!#4Uji2R3Hx!#5L$RO!$oA/O8!#oY2!#K,%!ul%BO2Q9`!#4#%!#I=%Q!#I81:BO1g03;aS:CQ2dQ2!#FR$O1!#IG%O2O2eQ!#KC18ZO4!#Kq4[O3Q!#Kl;[O3S:D!#Kl':D!#Kl5\!#Kl$_Q9M!#Kl54?O2S:E!#;:$9d!$^'&!sL%!#b&$2S:F!u]:EO1S:G!#Ko,:H!#Ko~!#Ko@!#KPv!v=%IO3S:!}$'S:K!#31G!#A@'!#KzG!#Ko4!tI%LO2S:M!wc$n!wc&!|;/Q!#Kip:FQ:H!#@D~!#@DF:IQ4oQ9j!#@DB:F!#@DlQ!#Kd-:E!#Kd~!#KdO:K!#GoI:N!#Kd+:M!#G_5:O!#Kd~!#Kd~!#Kd^:J!#Kd$:P!#KdV:Q!#Kd2:L!#Kd?:R!#Kdn!#Gn-:E!#Gn1:EQ9zO2S:S!#Gf,Q!#Ga':E!#E?%T!#Fp%:SO2S:U!#8&$!s<+!so%!#GW+VQ:2Q:TQ:U!sJ3!#GB$WO2Q:5Q:T!#G=?!#Fp':7Q:SQ:WQ!#F`^:9!tN$E!#E8%:E!#Ey&Q!#E%0V!#E%~!#E%u:J!#CPS:P!#E%4!#CM]!#9Y$X!#CM0X!#CM%YO2O2Q!#Bz6Q!#Bel!s+$!#B^J!t}%Z!#@:$:B!#@:,!#@/;ZO1Q!#Ba$8Y!sf$!#BaA]!#Ba6^!#Ba>^O3S:[!#Ba+[!#Ba5_!#Ba$cQ9L!#gO6`O2S:\!uM&E!#Ba0!#|w$2S:]!uX:\O1S:^!#Ba-_!#Ba~!#Ba~!#Ba8!v=%`O3S:a!#Ba'b!|iH!#Bab!tI%cO2S:d!wc$L!#Ba~!#Ba%]Q:_!#Ba~!#BaG`Q4oQ:I!#BaC]!#Baz\!#Ba~!#BaPb!#>lJe!#Ba,d!#>\6f!#Ba~!#Ba~!#Ba_a!#Ba%g!#BaWh!#Ba3c!#Ba@i!#Ba{\!#Ba2\!#Ba%j!#Ba8\!#Ba%k!#Ba&jO2S:l!#:Q%k!#B=,\!#Ba,mQ:2Q:kQ:l!sJ3!#Ba$n!#Ba%k!#BaLjQ:n!#Bac!tQ$!#Ba%\!#Ba9m!#Ba~!#Bava!#BaTg!#Bao!#9Y$o!#Ba0o!#Ba%p!#Ba~!#BaW!t}%q!#@:%Z!#Ba-!#@/:q!#Ba'4?!sf$!#BaAa!#Ba6b!#Ba>bO3S:r!#Ba+r!#Ba5c!#Ba$fQ9K!#Ba55CO2S:s!uM&\!#Ba0!$?y$2S:t!uX:sO1S:u!#Ba-v!#Ba~!#Ba~!#Ba8!v=%!uP$x!#Ba'y!|iH!#Bab!tI%zO2S:{!wc$c!#Ba~!#Ba%tQ:v!#Ba~!#BaGwQ4oQ:`!#BaCt!#Bazs!#Ba~!#BaPy!#>lJ|!#Ba,{!#>\6}!#Ba~!#Ba~!#Ba_x!#Ba%~!#BaV;0!#Ba3z!#Ba?;1!#Ba{s!#Ba2s!#Ba$;2!#Ba8s!#Ba$;3!#B#%;2O2S;4!#8&$!s<+!so%!#Ba';5Q:2Q;3Q;4!sJ3:3O2S;6!#Ba$;3!#BaK;2Q;6!#BacsQ:!%rV&:s!#Ba8;5!#Ba~!#Bavx!#BaT~!#Bao5CO2S;7!#Ba/;7!#Ba$;8!#Ba~!#BaW!t}%9!#@:%q!#Ba-!#@/9;9!#^D+`!sf$!#BaAd!#Ba6e!#Ba>eO3S;:!#Ba';:!#Ba5f!#Ba$jQ9J!#^D6gO2S;;!uM&s!#^D1!#C%%;<!uX:;O1S;=!#Ba,;>!#^D~!#^D~!#^D9!v=$?O3S;@!#Ba&;A!|iH!#^Dc!tI$BO2S;C!wc$z!#Ba~!#Ba$;<Q;>!#Ba~!#BaF;?Q4oQ:w!#BaB;<!#Bay;;!#Ba~!#BaO;A!#>lJD!#Ba+;C!#>\6E!#Ba~!#Ba~!#Ba^;@!#Ba$;F!#BaWG!#Ba2;B!#Ba@H!#Baz;;!#Ba1;;!#Ba%I!#Ba7;;!#Ba%J!#Ba&IO2S;!&|C%!s<+!so%!#Ba+LQ:2Q;JQ;K!sJ3!#Ba$M!#Ba%J!#BaLIQ;M!#Bab;;Q;;!#Ba%;;!#Ba9L!#Ba~!#Bau;@!#BaS;F!#^DpgO2S;N!#Ba0N!#Ba%O!#^D~!#^DX!t}$P!#@:$;9!#@:,!#@/;P!#Ba'5C!sf$!#BaAh!#Ba6i!#Ba>iO3S;Q!#Ba+Q!#Ba5j!#Ba$oQ9I!#Ba6lO2S;R!uM&;!#Ba1l!um&S!uX:RO1S;T!#Ba-U!#Ba~!#Ba~!#Ba9!v=$VO3S;W!#Ba'X!|iH!#Bac!tI$YO2S;Z!wc$B!#Ba~!#Ba%SQ;U!#Ba~!#BaGVQ4oQ;?!#BaCS!#BazR!#Ba~!#BaPX!#>lJ[!#Ba,Z!#>\6\!#Ba~!#Ba~!#Ba_W!#Ba%]!#BaW^!#Ba3Y!#Ba@_!#Ba{R!#Ba2R!#Ba%`!#Ba8R!#Ba%a!#Ba&`O2S;!+3g%!s<+!so%!#Ba+cQ:2Q;aQ;b!sJ3!#Ba$d!#Ba%a!#BaL`Q;d!#BacRQ;R!#Ba&R!#Ba9c!#Ba~!#BavW!#BaT]!#BaplO2S;e!#Ba0!&/r%;f!#Ba~!#BaX!t}$g!#@:%P!#Ba-!#@/:g!#^D+!#@z$!#BaAm!#Ba6n!#Ba>nO3S;h!#Ba+h!#Ba5o!#Ba$sQ9H!#Ba6pO2S;i!uM&R!#Ba1p!um&j!uX:iO1S;k!#Ba-l!#Ba~!#Ba~!#Ba9!v=$mO3S;!%|o&S;o!|iH!#Bac!tI$!s'$q!wc$Y!#Ba~!#Ba%jQ;l!#Ba~!#BaGmQ4oQ;V!#BaCj!#Bazi!#Ba~!#BaPo!#>lJ!$~',;q!#>\6!$~'~!$~'~!$~'_;n!#Ba%!$~'W;!$~'3;p!#Ba@v!#Ba{i!#Ba2i!#Ba%w!#Ba8i!#Ba%x!#Ba&wO2S;y!#:Q%x!#B=,i!#Ba,zQ:2Q;xQ;y!sJ3!#Ba${!#Ba%x!#BaLwQ;{!#BaciQ;i!#Ba&i!#Ba9z!#Ba~!#Bavn!#BaTt!#BappO2S;|!#Ba0|!#Ba%}!#Ba~!#BaX!t}$~!#@:%g!#Ba-!#@/:~!#Ba+l!sf$!#BaAq!#Ba6r!#Ba>rO3S<0!#Ba'<0!#Ba5s!#Ba$vQ9G!#Ba54|O2S<1!uM&i!#Ba0!%SH$2S<2!uX9<1O1S<3!#Ba,<4!$u$~!$u$~!$u$9!v=$5O3S<6!#Ba&<7!|iH!$u$c!tI$8O2S<9!wc$p!#Ba~!#Ba$<2Q<4!#Ba~!#BaF<5Q4oQ;m!#BaB<2!#Bay<1!#Ba~!#BaO<!#>lJ<!%Pe'vQ<9!#>\5<;!#Ba~!#Ba~!#Ba^<6!#Ba$<<!#BaV<=!#Ba2<8!#Ba?<>!#Baz<1!#Ba1<1!#Ba$<?!#Ba7<1!#Ba$<@!#B#%<?O2S<!'90%!s<+!so%!#Ba'<BQ:2Q<@Q<A!sJ3:3O2S<C!#Ba$<@!#BaK<?Q<C!#Bab<1Q<!&dI&<1!#Ba8<B!#Ba~!#Bau<6!#BaS<<!#Bao!#9Y$D!#Ba/<D!#Ba$<E!#Ba~!#BaW!t}%F!#@:%~!#@:,!#@/;F!#Ba+p!sf$!#BaAt!#Ba6u!#Ba>uO3S<G!#Ba+G!#Ba5v!#Ba$zQ9F!#^D6wO2S<H!uM%<1!#^D1!#>G&I!uX:HO1S<J!#Ba-K!#^D~!#^D~!#^D9!v=$LO3S<M!#Ba'N!|iH!#^Dc!tI$OO2S<!#6S$8!#Ba~!#Ba%IQ<K!#Ba~!#BaGLQ4oQ<5!#BaCI!#BazH!#Ba~!#BaPN!#>lJQ!#Ba,P!#>\6R!#Ba~!#Ba~!#Ba_M!#Ba%S!#BaWT!#Ba3O!#Ba@U!#Ba{H!#Ba2H!#Ba%V!#Ba8H!#Ba%W!#Ba&VO2S<X!#:Q%W!#B=,H!#Ba,YQ:2Q<WQ<X!sJ3!#Ba$Z!#Ba%W!#BaLVQ<Z!#BacHQ<H!#Ba&H!#Ba9Y!#Ba~!#BavM!#BaTS!#^DpwO2S<[!#Ba0[!#Ba%\!#^D~!#^DX!t}$]!#@:%F!#Ba-!#@/:]!$u$+|!sf$!#BaAx!#Ba6y!#Ba>yO3S<^!#Ba+^!#Ba5z!#Ba$~Q9E!#Ba6{O2S<_!uM&H!#Ba1{!um&`!uX:_O1S<a!#Ba-b!#Ba~!#Ba~!#Ba9!v=$cO3S<d!#Ba'e!|iH!#Bac!tI$fO2S<g!wc$O!#Ba~!#Ba%`Q<b!#Ba~!#BaGcQ4oQ<L!#BaC`!#Baz_!#Ba~!#BaPe!#>lJh!#Ba,g!#>\6i!#Ba~!#Ba~!#Ba_d!#Ba%j!#BaWk!#Ba3f!#Ba@l!#Ba{_!#Ba2_!#Ba%m!#Ba8_!#Ba%n!#Ba&mO2S<!,=u%!s<+!so%!#Ba+pQ:2Q<nQ<o!sJ3!#Ba$q!#Ba%n!#BaLmQ<q!#Bac_Q<_!#Ba&_!#Ba9p!#Ba~!#Bavd!#BaTj!#Bap{O2S<r!#Ba0r!#Ba%s!#Ba~!#BaX!t}$t!#@:%]!#Ba-!#@/:t!#^D+!#<@$!#BaA|!#Ba6}!#Ba>}O3S<u!#Ba+u!#Ba5~eQ7HQ93Q9D!#Ba590O2S<v!uM&_!#Ba0!&L6$2S<w!uX:vO1S<x!#Ba-y!#Ba~!#Ba~!#Ba8!v=%zO3S<{!#Ba'|!|iH!#Bab!tI%}O2S<~!wc$f!#Ba~!#Ba%wQ<y!#Ba~!#BaGzQ4oQ<c!#BaCw!#Bazv!#Ba~!#BaP|!#>lI=0!#Ba,~!#>\5=1!#Ba~!#Ba~!#Ba_{!#Ba$=2!#BaV=3!#Ba3}!#Ba?=4!#Ba{v!#Ba2v!#Ba$=5!#Ba8v!#Ba$=6!#B#%=5O2S=!+|m%!s<+!so%!#Ba'=8Q:2Q=6Q=7!sJ3:3O2S=9!#Ba$=6!#BaK=5Q=9!#BacvQ<v!#Ba&v!#Ba8=8!#Ba~!#Bav{!#BaS=2!#Bao90O2S=:!#Ba/=:!#Ba$=;!#Ba~!#BaW!t}%<!#@:%t!#Ba-!#@/9=<!#Ba+{!sf$!#Ba@91!#Ba592!#Ba=92O3S==!#Ba'==!#Ba49!'LD$97Q9C!#Ba64O2S=>!uM&v!#Ba14!um&?!uX:>O1S=@!#Ba,=A!#Ba~!#Ba~!#Ba9!v=$BO3S=C!#Ba&=D!|iH!#Bac!tI$EO2S=F!wc$}!#Ba~!#Ba$=?Q=A!#Ba~!#BaF=BQ4oQ<z!#BaB=?!#Bay=>!#Ba~!#BaO=D!#>lJ!%4n'vQ=F!#>\6H!#Ba~!#Ba~!#Ba^=C!#Ba%I!#BaWJ!#Ba2=E!#Ba@K!#Baz=>!#Ba1=>!#Ba%L!#Ba7=>!#Ba%M!#Ba&LO2S=!-3r%!s<+!so%!#Ba+OQ:2Q=MQ=N!sJ3!#Ba$P!#Ba%M!#BaLLQ=P!#Bab=>Q=>!#Ba%=>!#Ba9O!#Ba~!#Bau=C!#BaTI!#Bap4O2S=Q!#Ba0Q!#Ba%R!#Ba~!#BaX!t}$!,%$%=<!#@:,!#@/;S!#Ba'90!sf$!#BaA5!#Ba66!#Ba>6O3S=T!#Ba+T!#Ba57!#Ba$:Q9B!#Ba52SO2S=U!uM&>!#Ba0!'&2$2S=V!uX:UO1S=W!#Ba-X!#Ba~!#Ba~!#Ba8!v=%YO3S=Z!#Ba'[!|iH!#Bab!tI%\O2S=]!wc$E!#Ba~!#Ba%VQ=X!#Ba~!#BaGYQ4oQ=B!#BaCV!#BazU!#Ba~!#BaP[!#>lJ^!#Ba,]!#>\6_!#Ba~!#Ba~!#Ba_Z!#Ba%`!#BaWa!#Ba3\!#Ba@b!#Ba{U!#Ba2U!#Ba%c!#Ba8U!#Ba%d!#Ba&cO2S=!+zp%!s<+!so%!#Ba+fQ:2Q=dQ=e!sJ3!#Ba$g!#Ba%d!#BaLcQ=g!#BacUQ=U!#Ba&U!#Ba9f!#Ba~!#BavZ!#BaT`!#Bao!#9Y$h!#Ba0h!#Ba%i!#Ba~!#BaW!t}%j!#@:%S!#Ba-!#@/:j!#Ba+4!sf$!#BaA8!#Ba69!#Ba>9O3S=k!#Ba+k!#Ba5:!#Ba$=Q9A!#Ba55EO2S=l!uM&U!#Ba0!'E4$2S=m!uX:lO1S=n!#Ba-o!#Ba~!#Ba~!#Ba8!v=%pO3S=!'p}'=r!|iH!#Bab!tI%sO2S=t!wc$\!#Ba~!#Ba%mQ=o!#Ba~!#BaGpQ4oQ=Y!#BaCm!#Bazl!#Ba~!#BaPr!#>lJu!#Ba,t!#>\6v!#Ba~!#Ba~!#Ba_q!#Ba%w!#BaWx!#Ba3s!#Ba@y!#Ba{l!#Ba2l!#Ba%z!#Ba8l!#Ba%{!#Ba&!sS$|!#:Q%{!#B=,l!#Ba,}Q:2Q={Q=|!sJ3!#Ba$~!#Ba%{!#BaLzQ=~!#BaclQ=l!#Ba&l!#Ba9}!#Ba~!#Bavq!#BaTw!#Bao5EO2S>0!#Ba/>0!#Ba$>1!#Ba~!#BaW!t}%2!#@:%j!#Ba-!#@/9>2!#Ba'2S!sf$!#BaA;!#Ba6<!#Ba><O3S>3!#Ba'>3!#Ba5=!#Ba$@!+$i%1PQ9!}['!#^109!uZ&4!uE99OO1S>5!#BN,>6!#BN~!#BNb9S!{hH!#A`V9V!v_$s!#AJ~!#AJ$>4Q>6!#AJ~!#AJF5hQ4oQ=p!#AJB>4!#AJy9OQ5aQ!'a`~!'a`k!#>8$9R!#>8$>7!#>8V>8!#>829U!#>8?>9!#>8z9O!'K+2O!#>8$>:!#>879O!#>8$>;!#=V%>:O2S><!#3l$!s<+!so%!#>8'>=Q:2Q>;Q><!sJ3:3O2S>>!#>8$>;!#>8K>:Q>>!#>8b9OQ9O!'I7&O!#>88>=!#>8~!#>8u9R!#>8S>7!#Ysp9O2S>?!#>80?!s=&@!#>8~!#>8K!'i{$>2!#;i,!#;^;^!#=}'5!'2P%!#=}@>!#=}6?!#=}>?O3S>A!#=}+A!#=}5@e!+-q,!s$;g03<A!t30!+7:$!t6$O2S>BQ8WQ27Q>BQ8[!s/'^!s/'b!s/'e!s/'i!s/'n!s/'r!s/'u!s/'y!s/'}!s/&92!s/'6!s/'9!s/'<!s/'?Q2[Q>B!/G$DS>CO4S>DeQ>Dg03=Pp,2fxQ1Qg03>bS>EQ3!+n7Q7ZO1S>FO1!s$?S>G!v[$5Q2]!s/-[Q25!+d|%>HQ2[Q1pQ7`!sW%IQ7bQ89Q>Cp+03jQ6fQ6g!+0\$Q1!-w3/g03@6Q7;Q1zO1S>JQ27Q7`Q6q!'^R$!s4,!/+|'>K!s<&7]!sE,5\!sS/5]!s40^!s40_!s40`!s4+7:!s/'[!s/';!+\1;!-QY5>LO1S>M!sb'\Q7:!sh'!-SQ03r!s\/N!s/$2!tA11Q!+[I$S>OO1S>P!sD3!s%_!t@&!s$HS>QO1S>RO1S>S!vT,6v!vb/6w!s40x!s40y!s4'g03AES>T!v81!+SI,12Q!,us0S>UO1O2S>VQ7;g03BSS>W!,R?&>X!vR,!sw$>M!s72!t001Q1T!s~,Y!s~%Z!sV&>TQ>ZQ!sx->X!w74!sj%:!sj,[!yO,!sK$3qO1S>\!s</5s!s4/94!s4+>V!v@,75!vN/76!s407!s408O1Q2[!|s%3!s$aS>]Q27g03C1S>^g03D=S>_!+-0&aQ>P!+:J$>^Q!s=%5E!s=$S!s=22SQ5a!tk$4O1!sB294!sB'3!sB50!sB'2!sB48{!sB'1!sB5w!sB'0!sB44|!sB&6~!s^5p!sB'}!sB5l!sB'|!sB5g!sB'{!sB45C!sB'z!s^5`!sB'_!tv5?!sB&5a!s^5Y!w,$KO4Q2[Q>^!xXCS>`Q>FQ!+?<$!+Jr'!+Ja'87Q!+@I4!{|%7g!{-%a!+?{4!#6j%Q!sB8:!s=85\!s=9]!s=9^!s=9_!s=9`!s=9a!s=86!sk96r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!y#972!s=93!s=94!s=95!s=96!s=97!s=98!s=%!+Gr,!s$`!t-$TQ8V!s/'Z!s/']!s/'a!s/'d!s/'h!s/'m!s/'q!s/'t!s/'x!s/'|!s/&91!s/'5!s/'8!s/';!s/'>Q2[Q8T!~pEbO3Q2[!#Fk%8TO2O1Q>b!s9&!s%%7`Q1fO2Q5dO2Q7!'0_$9S>cQ7FQ4]Q2ag03EIS>dQ4a!,%k$2S>eQ2cQ!s9,Q!sU$O4S>fO2Q1?Q>eg03FXQ1QQ>EQ>GQ4wQ>HQ>Ig03G_Q1w!#DC%3^!z;$fO2Q>CO5Q!,&v&8Q>fO3dQ4xg03I1S>gQ16f0O1Q16f1!,FQ$1?Q16f2O1f1f0O!/|P$fQ5of3f2O2!s/%1O2O3S>h!#Mn$!sI,!-N/$!s/$0O2!sc&6f3O1!sA$!,sX%S>iQ>h!sB&4O1!t$$!sB&g03IO!,l]%3f0n20!#Kb&12!s-%0i2S2b!#N+$Si2T2b!-Oi$T!s+$QS>jQ!uM4>ipB112S!s+$T!s+$QS>kf0Q1<Q1xQ1GQ1wO1S>!#ka&1wO!,W1&!,IS$1x!uO$Q1<Q>lO2O3d!-=#%Df4f3!u#&!-3,-Pg03J3S>!,/e&k!+U1->ng03K>Q>cO1S>o!w-%PQ2!#O|&!/rW$3LHg03MVQ7bg03NdO2Q>oO2O2Q2]O3S>pQ!,-i&!w?%S>q!,-u%!-yP6!t`$OmS>r!#Nr+>nQ>cO4!,yF4!-{/3!sA%f0Q!,$L$!u7$Q7!u7&sO2O1g03R?S>tQ>n!s`%g03SL!sH&uO3!so$!#Q}$!#S2%2O2!vO/Q!vJ+l!vJ0vQ!v@0!um+!ud+n!ud8Q!u_0v!u_:l!u_CvQ!uU%Q>tQ>v!su'!uF9!,}CIn!tB1S>w!,}F9n!#V'$!,}FB40!xl%x!--RR!w=2n!w=0y!w==!t84!w43y!w4/>w!vt5y!vt/y!vt;!tl0o!tl0zQ>of1!tl5!v2+1!y'Fz!y':o!y':1!u5'z!u5/z!u59!x{I42!x{3{!x{942!x{J4!x{%|!x{S!w/'41!+_}->of3!w+51@f6f1O2Q!t54!w%2!sx%2!x%0}!y30{!v|+4!v|'}!v|/}!v|;!t`4!',2$!u{%5!xlE!ti%3!ti0~!y#943!y#:5!u%'~!u%/~!u%7!x}J6!x}2?0!x}:6!x}J8f!-:KU!vx29!vx-7!vxK6!vx/?1!vx/?0!v`+8!v`&?1!v`-?1!v`9!t577!t502!x/:7!x/:9!tM'2!tM/2!tM5!x,J:!x,33!x,::!x,J<!x,W!vD59!~20!wP-3!v%+<Q!,@N,4:!vu04!v</4!v<7!v#3!/#{1S?!w:,!,FN$zO1S?6g03TUS?7Q!s%L!s{&9gg03U]S?8Q5a!#C&&@!tH&!0/7'3O!03A$S?!#r|%O3Q:GQ!s[72:!sH,^!sH9=!sH,u!sH9C!sH+;=!sH9F!sH,T!sH9I!sH,k!sH9K!sH+<3!sH9N!sH,J!sH9Q!sH,a!sH9T!sH,x!sH9V!sH+=@!sH9X!sH,W!sH9Z!sH,n!sH&>RO2S?:O3Q>5!s9'OO2S?;!z-+S?<!#vg+!{/%!yv2!{/+;!{/0=Q>J!{/+=!{/'`!{/><!#3@9>Q?6Q!zwX!v#6<Q!z_C<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_D<!z_3!zT'!zI,!#7@$ef0O1Q?<Q>jQ!#Pf'{Q?6!#P^&z!#P^2{!#P^'?6O!#P^-!#<e&!0F,$z!,t+&<!sj$dO3Q?6O3Q!,VG$?6!sQ$!zr3>!zr:@f0!zql>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqD>!zqG012Nf1Q1{f0O6!yV5=!yV:?!{:$!yWj=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWD=!yWF+049Q1Og03VZS?>!-$m]!s['2dsQ9d!t]6?!y=&S??O2S?@f0!$Cl~!$Cl$!$43>7TQ4oQ!+np'!$C+D3dQ7VQ:=O2!$3F$!,c0sS?AQ3d!/u;+MO2S?BQ9dO2eQ7QQ5d!vr$d!$=U&d!+Z]'S?C!,KP%!#dj$!vx~!vxF!+h&$!,re+!vxG:>f0!vw|Q3dQ9{!v@&eQ3^Q1qQ?@O2g03X0S?DQ5aQ??O2O6OC!0[VN!#5p0@O3S?EQ?E!,>:$<Q!|_`!#6tA@!#6t,S?F!}/%:E!sP8!#6|$S?GO2S?H!}/~!}/N!+TO'!}/LX!}/~IQ3dQ?BQ:E!|z9:E!|z-J!|z~!|zS!+M@$!|zRY!|z~!t/$S!|z3HO2Q!|u&G!|uXQ?FQ:GQ?HO3S?KQ?K!|rk!|uBA!#@kCA!#@k,S?!0>,%:\!sP9=!}?%MO2S?N!}?~!}?Oa!}?So!}?~O!}?'\!}?:\!}?-P!}?~!}?Tg!}?Vp!}?~!}?$j!}?3N!}?,M!}?ZLQ:^Q?NO3S?QQ?Q!}?n!}BBB!}BDB!#K/CB!#K/,S?R!}d&s!sP9C!}d%SO2S?T!}d~!}dOx!}dR;7!}d~U!}d's!}d:s!}d-V!}d~!}dT~!}dU;8!}d~!t/$2!}d3T!}d,S!}dZRQ:uQ?TO3S?WQ?W!}dq!}gBC!}gDC!}gDC!#UpCC!#Up,S?X!~1%;;!sP9F!~1%YO2S?Z!~1~!~1N!'yX'!~1LN!~1~[!~1&;;!~19;;!~1-\!~1~!~1S!'rI$!~1RO!~1~!~1$I!~13Z!~1,Y!~1ZXQ;=Q?ZO3S?]Q?]!~1t!~4BD!~4DD!~4DD!~4DD!#`~CD!#`~,S?^!~V&R!sP9I!~V%_O2S?`!~V~!~VOW!~VSe!~V~a!~V'R!~V:R!~V-b!~V~!~VT]!~VVf!~V~!~V$`!~V3`!~V,_!~VZ^Q;TQ?`O3S?cQ?c!~Vw!~YBE!~YDE!~YDE!~YDE!~YDE!#lYCE!#lY,S?!0NH$Q;i!sP9K!~{%eO2S?f!~{~!~{On!~{S|!~{~g!~{'i!~{:i!~{-h!~{~!~{T!#hYU;}!~{~!~{$w!~{3f!~{,e!~{ZdQ;kQ?fO3S?iQ?i!~{z!~~BF!~~DF!~~DF!~~DF!~~DF!~~DF!#xYCF!#xY,S?!-'}$Q<1!sP9N!#3H$kO2S?l!#3H~!#3HL!'JN'!#3HJ<D!#3H}m!#3H%<1!#3H8<1!#3H,n!#3H~!#3HQ!'C?$!#3HP<E!#3H~3dQ<?!#3H2l!#3H+k!#3HYjQ<3Q?lO3S?oQ?o!#3H|!#3KAG!#3KCG!#3KCG!#3KCG!#3KCG!#3KCG!#3KCG!$+~CG!$+~,S?!vq%Q<H!sP9QO2O2S?qO2S?r!#3m~!#3mMM!#3mR[!#3m}s!#3m&H!#3m9H!#3m,t!#3m~!#3mRS!#3mU\!#3m~3dQ<V!#3m2r!#3m+q!#3mYpQ<JQ?rO3S?uQ?u!#3m~!#3pBH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!#3pCH!$9pCH!$9p,S?v!#4:%_!sP9TO2O2S?wO2S?x!#4:~!#4:Md!#4:Rr!#4:}y!#4:&_!#4:9_!#4:,z!#4:~!#4:Rj!#4:Us!#4:~3dQ<m!#4:2x!#4:+w!#4:YvQ<aQ?xO3S?{Q?{!#4:~!#4=EI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!#4=CI!$G/CI!$G/,S?|!#4_%v!sP9VO2O2S?}O2S?~!#4_~!#4_M{!#4_Q=:!#4_|@0!#4_&v!#4_9v!#4_+@1!#4_~!#4_Q!&oz$!#4_P=;!#4_~3dQ=5!#4_2~!#4_+}!#4_Y|Q<xQ?~O3S@2Q@2!#4_~!#4_%!#4bAJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!#4bCJ!$TkCJ!$Tk,S@3!#5+$=>!sP9XO2O2S@4O2S@5!#5+~!#5+L!&iT'!#5+KQ!#5+}6!#5+%=>!#5+8=>!#5+,7!#5+~!#5+RI!#5+UR!#5+~3dQ=L!#5+1@5!#5+'@4!#5+X@3Q=@Q@5O3S@8Q@8!#5+~!#5++!#5/AK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!#5/CK!$btCK!$bt,S@9!#5Q%U!sP9ZO2O2S@:O2S@;!#5Q~!#5QMZ!#5QRh!#5Q}<!#5Q&U!#5Q9U!#5Q,=!#5Q~!#5QR`!#5QUi!#5Q~3dQ=c!#5Q2;!#5Q+:!#5QY9Q=WQ@;O3S@>Q@>!#5Q~!#5Q/!#5TAL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!#5TCL!$qJCL!$qJ,S@?!#5v%lQ?:!#5V~!#5VMq!#5VQ>!}j}S@@!#5V&l!#5V9l!#5V,A!#5V~!#5VRw!#5VT>1!#5V~3dQ=z!#5V1?:O2S@B!#5Y%>RO2S@C!#5\W?!$yV&S@DQ@D!#5\~!#5\2!#5_AM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!#5_CM!%$'5S@!$v8$Q9OQ?!#D?~!#D?M!-zp'!#5gK?!#5g}F!#5g%9O!#5g89O!#5g,G!#5g~!#5gQ!&?Y$!#5gQ@!#5g~3dQ>:!#5g2;O2S@H!#5g&OO2S@I!#5gWE!%07&S@JQ@J!#5g%g03YFS@K!%POF!1rXG4!1rXI4!1rXRfPQ@K!tl>O!%8g9QQ!2^^'!t}7!1Ez0!2]d5Q!&;2$!u:/1@fS!%Vu,!1F=J!#95L!#98AN!%3~&@LO2S@MO3S@N!#9A8N!%&H&@!yQ$PO3S@Q!#9J8N!$xZ&@RO2S@SO3S@T!#9S8N!$nG&@UO2S@VO3S@W!#9\8N!$cg&@XO2S@YO3S@Z!#9e8N!$Xb&@[O2S@\O3S@]!#9n8N!$M8&@^O2S@_O3S@`!#9w8N!$AA&@aO2S@bO3S@c!#:$8N!$4}&@dO2S@eO3S@f!#:18N!$$<&@gO2S@hO3S@i!#::8N!#s-&@jO2S@kO3S@l!#:C8N!#eS'mO2S@nO3S@o!#:L8N!#WS'pO2S@qO3S@r!#:U+s!~L,tQ7H!|=5N!|=:PQ1{Q@t!|>/!#3oM@tQ@t!#3a%S@u!|w%Q@t!t@$O2S@v!|Z$!#69$Q@tO2S@w!}0;PO4S@x!}36R!}3-!2PG5S@yQ2`Q!2_2&Q@tO3S@zO2S@{O2S@|O2S@}O2S@~O2f@Q7HQ@uQ@~f0!s1$vQ@}Q7Hg03Y`SA0Q1QQ@t!-~o%@LO5Q1PQ!s=+!-ZH$@OO5SA1!s@1\!s@$RO5SA2!s@1s!s@$UO5SA3!s@0!,`=$@XO5SA4!s@1R!s@$[O5SA!tP1!,%S$@^O5SA6!s@0!+f2$@aO5SA7!s@1H!s@$dO5SA8!s@1_!s@$gO5SA9!s@1v!s@$jO5SA:!s@0!'P^$@mO5SA;!s=-U!s=$pO5SA<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2SAFO2g03ZhSAG!sv$s!wH+!#Bj$Q!s>&r!s>,=lQ?:!s>'o!s>-UQ@q!s>'l!s>->Q@n!s>'i!s>,<vQ@k!s>'f!s>-_Q@h!s>'c!s>-HQ@e!s>'`!s>-1Q@b!s>']!s>,;iQ@_!s>'Z!s>-RQ@\!s>'W!s>-;Q@Y!s>'T!s>,:sQ@V!s>'Q!s>-\Q@S!s>'N!s>-EQ@Pg03\<SA!%F[%Q!-vy$!sF%!#Bm~!#BmC9kQ7@!%F:N!%WX$:=Q:=!~]$!#Bqw!v1e9rQ9s!/C_0XO3SAI!trkSAJ!tuguQ9v!/AK0!tu$K!tukQ3dQ9{Q4~O2eSALO8QAJQA!z3g:NQ:OQ!vooM!#L62?J!&b0%!#K}i:QQ:RQ!v{q:S!v{'N!#gs&PO2SAO!#gv&OO2SAPO6SAQ!uV0!1BG$9{Q:EO2SAR!ug&9d!#F8'!#Nh~!~n$g03]^SAS!~~9!#3=?tQ!%HH0!sS?!%E0$!#3j'!#3lF!v;%:>Q:X!&u$$:YQ:=!v8%!#3yx5=Q!wJ%:S!wJ&eQAOQAPO6O=!|CmeQ:f!|CpT!|C4P!|CrhQ:i!|Csj!|C'U!|C'SO2SAV!|C'RO2SAWO6SAX!|C:\O2SAY!ug&!|C~!|C4Q!|>^a!|>Ig!|>^o!|>&p!|>~!|>'Y!x:&!|>+VQAW!|>q|Q:}!|>pZ!|>4V!|>q;0Q;1!|>r;2!|>'[!|>'VO2SA\!|>'UO2SA]O6SA^!|>:sO2SA_!ug&!|>~!|>px!|>I~!|>];7!|>%;8!|>~!|>'_!x:&!|>+\QA]!|>p;DQ;E!|>p`!|>4\!|>rGQ;H!|>sI!|>'a!|>'YO2SAb!|>'XO2SAcO6SAd!|>9;;O2SAe!ug&!|>~!|>o!%D-,!sS?!%@n$!|>ZN!|>&O!|>~!|>'e!x:&!|>+bQAc!|>q[Q;\!|>pf!|>4b!|>r^Q;_!|>s`!|>'g!|>'\O2SAh!|>'[O2SAiO6SAj!|>:RO2SAk!ug&!|>~!|>pW!|>I]!|>^e!|>&f!|>~!|>'k!x:&!|>+hQAi!|>qrQ;s!|>pl!|>4h!|>ruQ;v!|>sw!|>'m!|>'_O2SAn!|>'^O2SAoO6SAp!|>:iO2SAq!ug&!|>~!|>pn!|>It!|>^|!|>&}!|>~!|>'!,rn$w!|>,nQAo!|>p<:Q<;!|>pr!|>4n!|>q<=Q<>!|>r<?!|>'s!|>'bO2SAt!|>'aO2SAuO6SAv!|>9<1O2SAw!ug&!|>~!|>o!%<#,!sS?!%8g$!|>Y<D!|>%<E!|>~!|>'w!x:&!|>+tQAu!|>qQQ<R!|>px!|>4t!|>rTQ<U!|>sV!|>'y!|>'eO2SAz!|>'dO2SA{O6SA|!|>:HO2SA}!ug&!|>~!|>pM!|>IS!|>^[!|>&\!|>~!|>'}!x:&!|>+zQA{!|>qhQ<i!|>p~!|>4z!|>rkQ<l!|>sm!|>&B0!|>'hO2SB1!|>'gO2SB2O6SB3!|>:_O2SB4!ug&!|>~!|>pd!|>Ij!|>^r!|>&s!|>~!|>&!wE%<m!|>+B1QB2!|>p=0Q=1!|>oB5!|>3@1!|>q=3Q=4!|>r=5!|>'6!|>'kO2SB7!|>'jO2SB8O6SB9!|>:vO2SB:!ug&!|>~!|>p{!|>H!%+s$!|>Y=:!'pP%;!|>~!|>':!x:&!|>+7QB8!|>qGQ=H!|>p;!|>47!|>rJQ=K!|>sL!|>'<!|>'nO2SB=!|>'mO2SB>O6SB?!|>9=>O2SB@!ug&!|>~!|>o!%'E,!|>@I!|>^Q!|>&R!|>~!|>'@!x:&!|>+=QB>!|>q^Q=_!|>pA!|>4=!|>raQ=b!|>sc!|>'B!|>'qO2SBC!|>'pO2SBDO6SBE!|>:UO2SBF!ug&!|>~!|>pZ!|>I`!|>^h!|>&i!|>~!|>'F!x:&!|>+CQBD!|>quQ=v!|>pG!|>4A!|>rxQ=y!|>sz!|>'HQ@BQ@CO6SBI!|$:lO2SBJ!uQ&!|$~!|$pq!|$Iw!|$]>0!|$%>1!|$~!|$'J!w|&!|$'!w{&!|$n9TQ9W!|$pK!|$4G!|$q>8Q>9!|$r>:!|$'LQ@HQ@IO6SBM!|$99OO2SBN!uQ&!|$~!|$o!$ru,!sS?!$o]$!|$Z?!|$&@!|$~!|$'N!w|&!|$+!w{%O=Q7HQA1QAF!$X1&s!$_l'!$[a2!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a0!s>,!$[a0!s>+!$[a1!s>,!$[a$HQ@NQ!04A$!s>%!{=~!{=$!zQ@:JQ7@!&pLN!$[A%XQ:X!$[A|AMQANO8!s-%QATQ!$Ix7:S!$Ix$B!&fd$PQ:E!#34~!#34e!$Rc$!$IxO!wa+!#34MY!$Ix/X!#34~5=Q!wE%:j!wE&!$Ix/!x-%ZQ!$Eh7:S!$Eh$BP!x-$V!x-~!x-q!$EhN!x-Y!$Eh-!x-~!x-%!wE$;2!x-,!$Eh+!x-%`Q!$AX7:S!$AX$BQ!x-$\!x-~!x-p!$AXO!x-Z!$AX,!x-~!x-%!wE$;I!x-,!$AX+!x-%fQ!$=H7:S!$=H$B!$bU$b!x-~!x-q!$=HN!x-Z!$=H,!x-~!x-%!wE$;`!x-,!$=H+!x-%lQ!$987:S!$98$BS!x-$h!x-~!x-q!$98N!x-Z!$98,!x-~!x-%!wE$;w!x-,!$98+!x-%rQ!$5$7:S!$5$$BT!x-$n!x-~!x-p!$5$O!x-Y!$5$-!x-~!x-%!wE$<?!x-,!$5$+!x-%xQ!$0p7:S!$0p$B!&zV$t!x-~!x-q!$0pN!x-Z!$0p,!x-~!x-%!wE$<V!x-,!$0p+!x-%~Q!$+`7:S!$+`%V!x-$z!x-~!x-q!$+`N!x-Z!$+`,!x-~!x-%!wE$<m!x-+!$+`,!x-$B5Q!$$P7:S!$$P%WQ!$$P$!x-~!x-p!$$PN!x-Y!$$P-!x-~!x-%!wE$=5!x-,!$$P+!x-%;Q!#|@7:S!#|@%X!x-$7!x-~!x-p!#|@O!x-Z!#|@,!x-~!x-%!wE$=L!x-,!#|@+!x-%AQ!#x07:S!#x0%Y!x-$=!x-~!x-q!#x0N!x-Z!#x0,!x-~!x-%!wE$=c!x-,!#x0+!x-%GQ!#t67:S!#t6%Z!x-$A!x-~!x-q!#t6N!x-Y!#t6-!x-~!x-%!wE$=!#?e&!#t6/!x-%KQ!#p<7:S!#p<%[!x-$G!x-~!x-p!#p<O!x-Z!#p<,!x-~!x-%!wE$>:!x-,!#p</2QAE!#p<,!%Ph%!#p<3!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>+!#p<1!s>'!#p<2!s>+!#p<1!s>+!#p<1!s>'!#p<%HQ@QQ!0a\$!s>%!#o|~!#o|DaQ7@!'W1N!#o|%oQ:o!#o|}TQAUO8!s-%!#jt<j!#jt%\Q!#jt%\!~t~!~th!#oO$!#jtOa!~tUp!#jt/o!~t~!~t$!wE$;2!wE&!#jt/!x-%!#jt:j!#jt%]Q!#jt%!x-~!x-n!#jtP!x-Y!#jt,!x-~!x-%!wE$;I!x-,!#jt+!x-%!#jt:j!#jt%^Q!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$;`!x-,!#jt+!x-%!#jt:j!#jt%!%@v$h!x-~!x-q!#jtO!x-Y!#jt,!x-~!x-%!%@v$w!x-,!#jt+!x-%!#jt:j!#jt%`Q!#jt%!x-~!x-n!#jtP!x-X!#jt-!x-~!x-%!wE$<?!x-,!#jt+!x-%!#jt:j!#jt%!'Oi$t!x-~!x-q!#jtO!x-Y!#jt,!x-~!x-%!wE$<V!x-,!#jt+!x-%!#jt:j!#jt%bQ!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$<m!x-+!#jt,!x-$!#jt;j!#jt%cQ!#jt%!x-~!x-o!#jtO!x-X!#jt-!x-~!x-%!wE$=5!x-,!#jt+!x-%!#jt:j!#jt%!$jw&!x-~!x-o!#jtP!x-Y!#jt,!x-~!x-%!wE$=L!x-,!#jt+!x-%!#jt:j!#jt%eQ!#jt%!x-~!x-o!#jtO!x-Y!#jt,!x-~!x-%!wE$=c!x-,!#jt+!x-%!#jt:j!#jt%fQ!#jt%!x-~!x-o!#jtO!x-X!#jt-!x-~!x-%!&fD$!#?e&!#jt/!x-%!#jt:j!#jt%gQ!#jt%!x-~!x-n!#jtP!x-Y!#jt,!x-~!x-%!wE$>:!x-,!#jt/3QAD!#jt,!&<D%!#jt3!s>'!#jt2!s>+!#jt1!s>+!#jt1!s>'!#jt2!s>+!#jt1!s>+!#jt1!s>+!#jt1!s>'!#jt2!s>+!#jt1!s>+!#jt$HQ@TQ:!u~-!#j\~!#j\DxQ7@!+8%N!#j\$;7Q;7!#j\}ZQA[O8!s-%!#eT;;2!#eT%hQ!#eT%s!~\~!~\h~Q!#eTSx!~\T;8!#eT-;7!~\~!~\$!wE$;I!wE&!#eT/!x-%!#eT9;2!#eT%iQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$;`!x-,!#eT+!x-%!#eT9;2!#eT%jQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$;w!x-,!#eT+!x-%!#eT9;2!#eT%!%q|$n!x-~!x-p!#eTP!x-X!#eT,!x-~!x-&!wE$<?!x-,!#eT+!x-%!#eT9;2!#eT%lQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$<V!x-,!#eT+!x-%!#eT9;2!#eT%!'{$$z!x-~!x-q!#eTO!x-Y!#eT+!x-~!x-&!wE$<m!x-+!#eT,!x-$!#eT:;2!#eT%nQ!#eT%!x-~!x-o!#eTO!x-X!#eT,!x-~!x-&!wE$=5!x-,!#eT+!x-%!#eT9;2!#eT%oQ!#eT%!x-~!x-n!#eTP!x-Y!#eT+!x-~!x-&!wE$=L!x-,!#eT+!x-%!#eT9;2!#eT%pQ!#eT%!x-~!x-o!#eTO!x-Y!#eT+!x-~!x-&!wE$=c!x-,!#eT+!x-%!#eT9;2!#eT%qQ!#eT%!x-~!x-o!#eTO!x-X!#eT,!x-~!x-&!wE$=!#?e&!#eT/!x-%!#eT9;2!#eT%rQ!#eT%!x-~!x-n!#eTP!x-Y!#eT+!x-~!x-&!wE$>:!x-,!#eT/4QAC!#eT+!&zX&!#eT2!s>+!#eT1!s>,!#eT0!s>,!#eT0!s>+!#eT1!s>,!#eT0!s>,!#eT0!s>,!#eT0!s>+!#eT1!s>,!#eT$HQ@WQ!1T2$!s>%!#e<~!#e<C;@Q7@!+k4N!#e<%NQ;N!#e<}`QAaO8!s-%!#`4<I!#`4%!+;#$bQ;;!~D~!~Dg!#dg$!#`4O!wa+!~DNO!#`4/N!~D~!~D$!wE$;`!wE&!#`4/!x-%!#`4:I!#`4%t!x-$h!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$;w!x-,!#`4+!x-%!#`4:I!#`4%u!x-$n!x-~!x-p!#`4O!x-Y!#`4-!x-~!x-%!wE$<?!x-,!#`4+!x-%!#`4:I!#`4%v!x-$t!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$<V!x-,!#`4+!x-%!#`4:I!#`4%!&Jj$z!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!&Jj$m!x-+!#`4,!x-$!#`4;I!#`4%xQ!#`4$!x-~!x-p!#`4N!x-Y!#`4-!x-~!x-%!wE$=5!x-,!#`4+!x-%!#`4:I!#`4%y!x-$7!x-~!x-p!#`4O!x-Z!#`4,!x-~!x-%!wE$=L!x-,!#`4+!x-%!#`4:I!#`4%z!x-$=!x-~!x-q!#`4N!x-Z!#`4,!x-~!x-%!wE$=c!x-,!#`4+!x-%!#`4:I!#`4%{!x-$A!x-~!x-q!#`4N!x-Y!#`4-!x-~!x-%!wE$=!#?e&!#`4/!x-%!#`4:I!#`4%|!x-$G!x-~!x-p!#`4O!x-Z!#`4,!x-~!x-%!wE$>:!x-,!#`4/5QAB!#`4,!'[L%!#`43!s>'!#`42!s>+!#`41!s>+!#`41!s>'!#`42!s>+!#`41!s>+!#`41!s>+!#`41!s>'!#`4%HQ@ZQ!1qE$!s>%!#_t~!#_tDWQ7@!,@RN!#_t%eQ;e!#_t}fQAgO8!s-%!#Zl<`!#Zl%!&f$$hQ;R!~+~!~+h!#_G$!#ZlOW!~+Uf!#Zl/e!~+~!~+$!wE$;w!wE&!#Zl/!x-%!#Zl:`!#Zl%~Q!#Zl%!x-~!x-n!#ZlP!x-X!#Zl-!x-~!x-%!0Zl$?!x-,!#Zl+!x-%!#Zl:`!#Zl$C!+c8$t!x-~!x-q!#ZlO!x-Y!#Zl,!x-~!x-$!wE%<V!x-,!#Zl+!x-%!#Zl:`!#Zl$C1Q!#Zl%!x-~!x-o!#ZlO!x-Y!#Zl,!x-~!x-%!wE$<m!x-+!#Zl,!x-$!#Zl;`!#Zl$C!ty$@1!x-~!x-q!#ZlO!x-X!#Zl-!x-~!x-%!t8%5!x-,!#Zl+!x-%!#Zl:`!#Zl$C3Q!#Zl%!x-~!x-n!#ZlP!x-Y!#Zl,!x-~!x-%!wE$=L!x-,!#Zl+!x-%!#Zl:`!#Zl$C4Q!#Zl%!x-~!x-o!#ZlO!x-Y!#Zl,!x-~!x-%!wE$=c!x-,!#Zl+!x-%!#Zl:`!#Zl$C5Q!#Zl%!x-~!x-o!#ZlO!x-X!#Zl-!x-~!x-%!wE$=!#?e&!#Zl/!x-%!#Zl:`!#Zl$C6Q!#Zl%!x-~!x-n!#ZlP!x-Y!#Zl,!x-~!x-%!wE$>:!x-,!#Zl/6QAA!#Zl,!+6x%!#Zl3!s>'!#Zl2!s>+!#Zl1!s>+!#Zl1!s>'!#Zl2!s>+!#Zl1!s>+!#Zl1!s>+!#Zl$HQ@]Q;!t--!#ZT~!#ZTDnQ7@!,h'N!#ZT%|Q;|!#ZT}lQAmO8!s-%!#UL<w!#UL$C7Q!#UL%i!}l~!}lh!'JnT!wa+!}lN}!#UL/|!}l~!}l$!wE$<?!wE&!#UL/!x-%!#UL:w!#UL%8Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$<V!x-,!#UL+!x-%!#UL:w!#UL%9Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$<m!x-+!#UL,!x-$!#UL;w!#UL%!'>>&!x-~!x-p!#ULO!x-X!#UL-!x-~!x-%!'>>&!x-+!#UL+!x-%!#UL:w!#UL%;Q!#UL%!x-~!x-n!#ULP!x-Y!#UL,!x-~!x-%!wE$=L!x-,!#UL+!x-%!#UL:w!#UL%<Q!#UL%!x-~!x-o!#ULO!x-Y!#UL,!x-~!x-%!wE$=c!x-,!#UL+!x-%!#UL:w!#UL%!s4$@A!x-~!x-q!#ULO!x-X!#UL-!x-~!x-%!tC$=!#?e&!#UL/!x-%!#UL:w!#UL%>Q!#UL%!x-~!x-n!#ULP!x-Y!#UL,!x-~!x-%!'3$&!x-+!#UL/7QA@!#UL+!+e+&!#UL2!s>+!#UL1!s>,!#UL0!s>,!#UL0!s>+!#UL1!s>,!#UL0!s>,!#UL$HQ@`Q!2Cc$!s>%!#U4~!#U4C<6Q7@!-1oN!#U4$<DQ<D!#U4}rQAsO8!s-%!#P+;<?!#P+%?Q!#P+$<1!}T~!}Tg!#T_$!#P+O!wa+!}TM<E!#P+-<D!}T~!}T$!wE$<V!wE&!#P+/!x-%!#P+9<?!#P+%!,<c$z!x-~!x-q!#P+N!x-Z!#P++!x-~!x-&!wE$<m!x-+!#P+,!x-$!#P+:<?!#P+%AQ!#P+$!x-~!x-p!#P+N!x-Y!#P+,!x-~!x-&!wE$=5!x-,!#P++!x-%!#P+9<?!#P+%B!x-$7!x-~!x-p!#P+O!x-Z!#P++!x-~!x-&!wE$=L!x-,!#P++!x-%!#P+9<?!#P+%C!x-$=!x-~!x-q!#P+N!x-Z!#P++!x-~!x-&!wE$=c!x-,!#P++!x-%!#P+9<?!#P+%D!x-$A!x-~!x-q!#P+N!x-Y!#P+,!x-~!x-&!wE$=!#?e&!#P+/!x-%!#P+9<?!#P+%E!x-$G!x-~!x-p!#P+O!x-Z!#P++!x-~!x-&!wE$>:!x-,!#P+/8QA?!#P+,!,5p%!#P+3!s>'!#P+2!s>+!#P+1!s>+!#P+1!s>'!#P+2!s>+!#P+$HQ@cQ!2Pn$!s>%!#Ol~!#OlDMQ7@!-MnN!#Ol%[Q<[!#Ol}xQAyO8!s-%!#Jd<V!#Jd%!,Q`$zQ<H!}<~!}<hS!#JdTM!}<U\!#Jd/[!}<~!}<$!1lS$m!wE&!#Jd/!x-$!#Jd;V!#Jd%GQ!#Jd%!x-~!x-o!#JdO!x-X!#Jd-!x-~!x-%!wE$=5!x-,!#Jd+!x-%!#Jd:V!#Jd%HQ!#Jd%!x-~!x-n!#JdP!x-Y!#Jd,!x-~!x-%!wE$=L!x-,!#Jd+!x-%!#Jd:V!#Jd%IQ!#Jd%!x-~!x-o!#JdO!x-Y!#Jd,!x-~!x-%!wE$=c!x-,!#Jd+!x-%!#Jd:V!#Jd%!'~h&!x-~!x-p!#JdO!x-X!#Jd-!x-~!x-%!'~h&!x-'!#Jd,!x-%!#Jd:V!#Jd%KQ!#Jd%!x-~!x-n!#JdP!x-Y!#Jd,!x-~!x-%!wE$>:!x-,!#Jd/9QA>!#Jd,!,Y<%!#Jd3!s>'!#Jd2!s>+!#Jd1!s>+!#Jd1!s>'!#Jd%HQ@fQ!2XY$!s>%!#JL~!#JLDdQ7@!-d$N!#JL%rQ<r!#JL}~QB0O8!s-%!#ED<m!#ED%LQ!#ED%_!||~!||hj!#EDTd!||Us!#ED/r!||~!||$!wE$=5!wE&!#ED/!x-%!#ED:m!#ED%MQ!#ED%!x-~!x-n!#EDP!x-Y!#ED,!x-~!x-%!wE$=L!x-,!#ED+!x-%!#ED:m!#ED%!+6|$=!x-~!x-q!#EDO!x-Y!#ED,!x-~!x-%!wE$=c!x-,!#ED+!x-%!#ED:m!#ED%OQ!#ED%!x-~!x-o!#EDO!x-X!#ED-!x-~!x-%!wE$=z!x-+!#ED,!x-%!#ED:m!#ED%PQ!#ED%!x-~!x-n!#EDP!x-Y!#ED,!x-~!x-%!wE$>:!x-,!#ED/:QA=!#ED,!,w@%!#ED3!s>'!#ED2!s>+!#ED1!s>+!#ED$HQ@iQ!2Z|$!s>%!#E+~!#E+D{Q7@!-tMN!#E+$=:Q=:!#E+|B5QB6O8!s-%!#?|;=5!#?|%QQ!#?|%v!|d~!|dg!#DW$!#?|P{!|dT=;!#?|-=:!|d~!|d$!wE$=L!wE&!#?|-!x-&!#?|9=5!#?|%RQ!#?|%!x-~!x-o!#?|O!x-Y!#?|+!x-~!x-&!wE$=c!x-,!#?|'!x-&!#?|9=5!#?|%SQ!#?|%!x-~!x-o!#?|O!x-X!#?|,!x-~!x-&!wE$=z!x-+!#?|+!x-&!#?|9=5!#?|%TQ!#?|%!x-~!x-n!#?|P!x-Y!#?|+!x-~!x-&!wE$>:!x-,!#?|/;QA<!#?|+!-7|&!#?|2!s>+!#?|1!s>,!#?|$HQ@lQ!2X#$!s>%!#?d~!#?dC=CQ7@!/#,N!#?d%QQ=Q!#?d};QB<O8!s-%!#:\<L!#:\%U!#:\%=>!|L~!|LhI!#:\S!wa+!|LNR!#:\/Q!|L~!|L$U!#:\%!wE%!#:\/!x-%!#:\:L!#:\%V!#:\%!x-~!x-p!#:\N!x-Y!#:\-!x-~!x-%!1z'$z!x-+!#:\,!x-%!#:\:L!#:\%!+8r$G!x-~!x-p!#:\O!x-Z!#:\,!x-~!x-%W!#:\%!x-+!#:\'!#:S+!-K:%!#:S3!s>'!#:S%HQ@oQ!2OY$!s>%!#:;~!#:;DZQ7@!/'oN!#:;%hQ=h!#:;}AQBBO8!s-%!#53<c!#53%X!#53&U!|'~!|'h`!#53TZ!|'Ui!#53/h!|'~!|'$X!#53&U!#533!x-%!#53:c!#53%Y!#53&!x-~!x-n!#53P!x-Y!#53,!x-~!x-%Y!#53&U!#531!1zA:Q@!4/i$@wQ@|Q7H!-Yo,lQ!-|'$5!s:,!228$>OO5!#6',!sN&!#6'&HQ@rQ!2Bc$!s>%!#5k~!#5kDqQ7@!/++N!#5k$>0Q>0!#5k}GQBHO8!s-%!|c=z!|c&Z!|c'l!|c~!|chw!|cUq!|cT>1!|c/>0!|c~!|c$Z!|c'l!#>p3HQ@sQ!23~$!|#$!{S~!{SF9RQ7@!-}pN!{S&?Q>?!{S~KQBLO8O4Q@w!#3r$xQ@{Q7!7he+fPQ2:O2SC[!7hb,SC\Q1P!sJ08O2SC]Q1GQ2gO1SC^O3SC_!sL3=O2SC`!7i02Ca!sN3FO2SCbQ1G!9U%&>LO2O1SCcO3SCd!sU3IO2SCe!sU/YO2SCfO1SCgO3SCh!sX3ZO2SCi!sX/UO2SCjO1SCkO3SCl!sX3KO2SCmQ1Gg03^BSCnQCfQ!2#V&!tj$oO3SCp!s^3CO2SCqQ1GQCnQCj!sY1rO3SCs!sY3NO2SCtQ1G!2'Te!s%D>QO1!s$cSCuO1SCvO3SCw!uD3QO2SCxQ1GQ>[O1SCyO3SCz!sL3VO2SC{Q1GQ5sO1SC|O3SC}!sL3XO2SC~Q1GQ94O1SD0O3SD1!sI0TO2SD2!t=$\O1SD3O3SD4O2SD5O2SD6O2SD7O2SD8O2SD9O2SD:O2SD;O2SD<O2SD=O2SD>O2g03^`SD!t&$!{e$!1Hf+N!1Hf-D@g03_>SDAQ>]!/7?&1!|=+fLQ2:O!4NG$=!|S,2SDBO6QC\Q!7pe+!:[t$!7pd+!}$,!~v$NQDB!ub'!sT+!sI+eQ1@fQ!tN$f0O6i2U1!2=|$UQ7HQC_QD>Q!uC&]!uC&D@Q!u'&8!u'&C^fLQ28!t}+C^O2SDCO6QC_!tw&C^!tq/C^!tk,C!tk&C^!s=$!t_'8!t_%!tZ-aQD=!tZ'`!tZ4=!v_-!#3+&fLQ2=!vc0!#3F'2SDDO6QCa!vg-!sC'!vk3!#3{+!u&'D!vo-!s\,!sQ0!u>'=!u>4dQD<!u>'b!u>4F!vr'cfLQ2F!vr,cO2SDEO6QCd!vr'c!vr0c!tn,E!vr'c!s=$!tZ'F!tZ4hQD;!tZ'e!tZ4I!tZ'gfLQ2I!tZ,gO2SDFO6QCh!tZ'g!tZ0g!tZ,F!tZ'g!s=$!tZ'I!tZ4lQD:!tZ'i!tZ4Z!tZ'kfLQ2Z!tZ,kO2SDGO6QCl!tZ'k!tZ0k!tZ,G!tZ'k!s=$!tZ'Z!tZ4pQD9!tZ'm!tZ4K!tZ'ofLQ2K!tZ,oO2SDHO6QCp!tZ'o!tZ0o!tZ,!#;t&Co!s=$!tZ'K!tZ4sQD8!tZ'q!tZ4C!tZ'rfLQ2C!tZ,rO2SDIO6QCs!tZ'r!tZ0r!tZ,I!tZ'r!s=$!tZ'C!tZ4wQD7!tZ't!tZ4N!}:+!#:O'1SDJfLQ2N!tg+DJO2O6!t?'tQDJ!1OB'DJ!to0v!to+!1Pq,DJQC!3b5&Cu!1Pq1DJ!1Pq'CvO!1Pq5!sd$!uW,N!uW4zQD6!uW'x!uW4Q!w3'yfLQ2Q!w3,yO2SDKO6QCz!w3'y!uB0y!w3,K!ur'y!s=$!tZ'Q!tZ4}QD5!tZ'{!tZ4V!tZ'|fLQ2V!tZ,|O2SDLO6QC}!tZ'|!tZ0|!tZ,L!tZ'|!s=$!tZ'V!tZ3D1QD4!tZ'~!tZ4!/G%$1QD0fLQ2X!xZ,0O2SDMO6QD1!xR'0!tZ/D0!tZ,M!wj'!s=%!tZ'X!tZ0!tQ%!#=A$!tQ0T!tQ'3fLQ2T!tQ,3O2SDNO6QD4!tQ'3!tQ03!tQ,N!tQ'3!s=$!tQ'T!tQ/!#T#<x!#G3$yQ@z!/3a$fJf1g03`Hf1Q2\Q2\Q4xf0O5O2i2V2Hr!tE$V!s+$0g03aYSDO!/3f,!/J=%Q!s;0r!#c2%!s;0o!#v\%!s;0l!$7W%!s;0i!$Ur%!s;0f!$yU%!s;0c!%JX%!s;0`!%x{%!s;0]!&Tf%!s;0Z!'5q%!s;0W!'tD%!s;0T!+`7%!s;0Q!,QJ%!s;0N!/-&$!s;/!/--+@Mg03bm!s@+O2QAJ!#T3/3dQ?C!,]%-AL!,mT&MO2SDP!,mT&LO2SDQO6g03d?SDRQ2gQ2fQ2hQ!7'k$DPO1Q!1KI%gQ9!1K<6?CQ7M!#U1~!#U1/!#PS@tQ4oQ!83FM3dQ:>Q7W!#T3|!,_6$7MO2eQDPQDQO6O7O9QAMQAQQ!w7/:EQ3]QAOO1Q!1EQ$2gQ:!1EQ6?J!w7~!w7Q!+nI$!w7RY!w7~!w7$:S!w7&!-~t&!w7$TQAX!w71\!w7$VO1Q!1?I$2gQ:!1?I6?P!w7~!w7Rg!w7Vp!w7~!w7%j!w7'!,Vs%!w7$ZQA^!w71s!w7$\O1Q!18t$2gQ:!18t6?V!w7~!w7R~!w7U;8!w7~!w7$;2!w7'!+j-%!w7$`QAd!w70;;!w7$bO1Q!11z$2gQ;!11z6?\!w7~!w7Q!&oJ$!w7RO!w7~!w7%I!w7'!+&a%!w7$fQAj!w71R!w7$hO1Q!1&[$2gQ;!1&[6?b!w7~!w7R]!w7Vf!w7~!w7%`!w7'!'H\%!w7$lQAp!w71i!w7$nO1Q!0zo$2gQ;!0zo6?h!w7~!w7R!#@4U;}!w7~!w7%w!w7'!&kw%!w7$rQAv!w70<1!w7$tO1Q!0r^$2gQ<!0r^6?n!w7~!w7Q!%Hc$!w7Q<E!w7~!w7$<?!w7'!&<Z%!w7$xQA|!w71H!w7$zO1Q!0j$$2gQ<!0j$6?t!w7~!w7RS!w7V\!w7~!w7%V!w7'!%j]%!w7$~QB3!w71_Q3]QB1O1Q!0`}$2gQ<!0`}6?z!w7~!w7Rj!w7Vs!w7~!w7%m!w7&!%F$&7O9!%#^%!w70v!w7$7O1Q!0WU$2gQ<!0WU6@1!w7~!w7Q!$R<$!w7Q=;!w7~!w7$=5!w7'!$~k%!w7$;QB?!w70=>!w7$=O1Q!0M`$2gQ=!0M`6@7!w7~!w7RI!w7VR!w7~!w7%L!w7'!$dv%!w7$AQBE!w71U!w7$CO1Q!0CF$2gQ=!0CF6@=!w7~!w7R`!w7Vi!w7~!w7%c!w7'!$PI%!w7$GQBI!w71lQ3]Q@BO1Q!09#$2g!09#8@A!w7~!w7Rw!w7U>1!w7~!w7%!#;'$!$AE+!w7$KQBM!w709O!w7$HO1Q!0-O$2g!0-O8@G!w7~!w7Q!$7'$!w7R@!w7~!w7$>:!w7'!$6i%7O9!#kG2i2W4HDT!3L1$Wi2X3HDT!s3$!3cA$W!s2qi2Y3Hms!s3$Y!s+$Di2Z4__rc!s4$Z!vA$Yi2[4Hinv!s4$[!7hE$n211100001012!s/$0!2NY$Di2\3Hf!#m/$\!sSE]2H!;Ye$]!sRC!s+$!9`a%n20!sL-123000i2^1e!u-$^i2_4Hsok!s4$_i2`3Hfb!s3$`i2a3Hv!s3%ai2b5Hpin!uy%bi2c4Hsc!xe%ci2d4Hsc!wS%di2e3A0!sA%ei2f3U!y^&fi2g3U!yq&gi2h3U2!959$hi2i3U2!#we$ii2j3U2!8T0$ji2k3U2!9#'$ki2l3U2!t%%li2m3U2!tC%mi2n3U1!97#$ni2o3U1!97E$oi2p2U!s?%pi2q2U!s>%qi2r2U!sq%ri2s2U!xY%si2t3UPV!s3$ti2u3UHD!s3$ui2v2U!{2%vi2w4UPV!tf%wi2x4UHD!s4%xi2y2UO!s2$yi2z4UPB!t6%zi2{4UST!tP%{i2|4UST!sB%|i2}3US!s3%}i2~3US!sN%~i303MZmpB2130i311!{O$31i323MH!s>%2!s9'33MP!s9%3!s9'43MW!s9%4!s9'53_H9pB0135i363HG!yp$36i373_H!~O$37!yW7!zQ0383_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSC!sF+0!ss;;3_H4!ss$;!sSE<3_H3!sS$<!sSE=3_H2!sS$=!sSE>3_H1!sS$>!uwE?3_H!s3$3?!sSE@2_H!sR$@!sR?2!sR$A3Hfl!xv$Ai3B4RODP!s4$Bi3C4RODS!s4$C!s:%!s2%i3D3HIN!t0$Di3E4HOUT!s4$E!ulEF5Hstrm!sU$F!uAEG3HPB!sS$G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2RF!wB$Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2Cw!s2$Pi3Q3Hol!s}$Qi3R3Hao!s3$R!weES4Eout!sT$S!sTET3Ein!sS$T!ubEU2Lh!sR$U!sREV2L!v5%V!sREW2Lw!sR$W!{TEX4HGO!#6-$Xi3Y3HR!s3%Yi3Z2HC!sm$Z!s+$<i3[2MF!s2$[!tSC!sL$=!sLH!~JF\3HR!tY%\!sSC!wiC!sl$?!sLH@!x]E]2Zs!sR$]!sxHN!v/HO!sLHP!xJC!v{%i3^2MP!s2$^!w/E_2M!}`%_!tRH!#6xE`3Hpb!sS$`!syH@!syEa3Har!sS$a!sSEb3Hsc!sS$b!sS'1!{s<c4Elb!x?%ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#<'$fi3g3HR!|j%g!t/Eh2H!#8E$h!u>+0!u>;i3HDI!}}$ii3j2P!#<C$ji3k2P!#<|$ki3l3P1!s?%li3m3P1!t9$3mi3n4reg!uC%no").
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
