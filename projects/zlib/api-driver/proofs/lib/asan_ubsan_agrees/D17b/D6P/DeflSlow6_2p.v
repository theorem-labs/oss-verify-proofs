(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_2p () := KReplay.lz_vm "#$l^C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P!t,$Slow6_1p2DI!sxr5HREGS!vM25Logic2eq00C8!vE[PropExec4getrK!wyD!y6>1Z!y//!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2le!uT@1C!zKx<ds_lookahead!tk<3mul!tNy9ds_w_size!wE_7BitsLib2BR!{ba2DP5DPImg5psegs!}QsFd!vdy>ds_lit_buf!vi$!u,rRZ!xk~indow!t-y7ds_prev!t+}!|D$!t+|strmI!~s?0!~s}hash!}N$!#8F9x00I!#8FZ6CatSim6msteps!#97gmkst!{]e6Segs6p7s6p_romC<!|Vn2p3FXG4Walk8fillr_pc!#?i;4bool00!#5j^9!#:1$Tac6reg_inK!t;<list!#<,3!sF31K!t{A2!#7gf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!}-l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#CL7notK!#JWB2!vDf5cell!xyi8p!#<T%!u/<3na!~_?!sE$!#EWl6ZIface7arr_len!s~xge!#3Kh6p!#?$$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#E`iBlkApi6p8zsl_outA!#F`q6RZmisc!s|r3CST!uwr5rod6p!tvsGDo!#Oa<sub!#5`75proj1!tYe:TreesRod6pAtrees_rod_clear!u`l!v]';got6p!t'%!uK=2!#4@r3arr!#Hxx8cs!|w&!x-<ad!#U-<6of_natC!#:o;length!u2y:cs_out_!#N_{<cs_avail_out!x]86eq_ind!|^r<region_facts!w_=pow!#[T=t!#70g6zp!#Gvc!sr'5zp_in!sq`!~I'@!#D1$!~H$apart!#3Mo3R!#3?f!sw-9trod_ok6p!#Rk7!#bA$0I4!x;&9micromega:ZM!s1';!xP%!tY$!#hJ=!#N&$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#S\=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#jK72eq!#U>C1!t:A=!t:0C!zh<4find!v^E!w%F7!#]88or!#Y6`!#4['5tr_lo!sqlhi!sqh8tr_sde!#F3s6wf_lbs!#4/?3!sD@!|nF5C;!u'n!#_@%hide!s~v6hidd!#Q\]!w,99dsh_flush!t#r8!#<I%i!}16;ZifyClasses;rew_iff_rev!#AR2Peano2lt!siB5mkrelI!#V4?!#uG34Znat5Nat2Z6inj_lt!#6jH5!#E{;3fs!#Cd,5Lists7ListDef3nth!#:@<prod!#|nk!#K&&3ZRF!syr<DSLOW_FRAME6K!uEA1!vF=snd!#{M@;bv_unsigned!#3]uwsz!}Va2DP2Zd4DS6p>ds6p!#zX,!#_Wd4cell!#H_;8eqb_spe!#ky<7reflect!#}z=3eqb!we<4andb!sa=lt!sC=8lt!tkB8BoolSpec00K!|9:6Forall02I!vj_!#n3$8sidecond!#<q`!st+c_deno!#L5_!#ou+3mkE!|3=app!t5i6NoVal!$#%r3dfF!#S4x?ds_dyn_ltree_fc!t4~yn_d!t4'!xAiF0'K!zuo5!st_!$2',4e!#I{$!tjo1K!$<C?5Instr;branch_!sX$2!uDp!tNU5!#7Ee<cell_read_a!#Zk88!#Zk$_r!#?7H1!#^T<modul!#dA<9mod_small!$$Gd3rd!#YI_!$9/-ed!#tHC1!$Bo:?!s<26BvBase=bytes_le_to_Z!#91B1!#8;e9scs!#8<n=!tj%_of_rev!#RT73a!|d$!|2o3!u3i7pins_okI!tjo0!#N^D4!zQkvv!v#i8vb_go!#<=^!#:42;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zlirg!su$!#Doe6!#ja$00K!srm!#4Lf7flat_ok!sqf6sok!spb!x8-!wA&!x8j;symex!#a_$!#YIu5dsC6p!xIf9sym!$Re%1!z4gsentry00I!tip!#Lrf3run!xJj!uZ$!ti%!$DK=N00!#V'@5bv_eq!|bgregs!|bk_reg!#4}jchang!$9_`!st-sr_pi!$=3`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#D+d!vF+_log!#oO9x01!#fQrHREGS_via!#Ke;tra!xph6s!$:@c!zX,:!$IU$_!$1_:6eq_sym!#L};7eqb_neq!#txE!#qa85False00!#PfS!#n$6!#|a:2!#O|C5Psatz06!sOK5!sOK7!sOK2!uFN!urO3!tOK4!#J9=3Pol!$dpA3".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition dsC6p : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrP.f_deflate_slow + 0x84)); (addr! (AddrP.f_deflate_slow + 0xa8)); (addr! (AddrP.f_deflate_slow + 0xb8)); (addr! (AddrP.f_deflate_slow + 0xc8)); (addr! (AddrP.f_deflate_slow + 0xec)); (addr! (AddrP.f_deflate_slow + 0xf4)); (addr! (AddrP.f_deflate_slow + 0x194)); (addr! (AddrP.f_deflate_slow + 0x1ac)); (addr! (AddrP.f_deflate_slow + 0x1d4)); (addr! (AddrP.f_deflate_slow + 0x1d8)); (addr! (AddrP.f_deflate_slow + 0x1e0)); (addr! (AddrP.f_deflate_slow + 0x2f8)); (addr! (AddrP.f_deflate_slow + 0x368)); (addr! (AddrP.f_deflate_slow + 0x370)); (addr! (AddrP.f_deflate_slow + 0x3f4)); (addr! (AddrP.f_deflate_slow + 0x424));
       (addr! (AddrP.f_deflate_slow + 0x410)); (addr! (AddrP.f_deflate_slow + 0x440)); (addr! (AddrP.f_deflate_slow + 0x480)); (addr! (AddrP.f_deflate_slow + 0x498)); (addr! (AddrP.f_deflate_slow + 0x4bc)); (addr! (AddrP.f_deflate_slow + 0x504)); (addr! (AddrP.f_deflate_slow + 0x52c)); (addr! (AddrP.f_deflate_slow + 0x544)); (addr! (AddrP.f_deflate_slow + 0x568)); (addr! (AddrP.f_deflate_slow + 0x5b4)); (addr! (AddrP.f_deflate_slow + 0x5bc));
       (addr! (AddrP.f_deflate_slow + 0x640)); (addr! (AddrP.f_deflate_slow + 0x67c)); (addr! (AddrP.f_deflate_slow + 0x6b4)); (addr! (AddrP.f_deflate_slow + 0x6cc)); (addr! (AddrP.f_deflate_slow + 0x6f0)); (addr! (AddrP.f_deflate_slow + 0x738)); (addr! (AddrP.f_deflate_slow + 0x778)); (addr! (AddrP.f_deflate_slow + 0x790)); (addr! (AddrP.f_deflate_slow + 0x7b4)); (addr! (AddrP.f_deflate_slow + 0x7fc)); (addr! (AddrP.f_deflate_slow + 0x808)); (addr! (AddrP.f_deflate_slow + 0x80c));
       AddrP.f_fill_window; AddrP.f_longest_match; AddrP.f__tr_flush_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy] [].

Definition LOC4 (sp : Z) (m : word -> option byte) : Prop :=
  cell DPImg.psegs m (sp - 128 + 16) 8 4294967295 /\ cell DPImg.psegs m (sp - 128 + 8) 8 4097.

(* [comment removed for export] *)
Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof using . intros P H; exact H. Qed.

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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DSH ROM mem S p zp ds flush ra sp.
Local Abbreviation DI := (DeflSlow6_1p.DI ROM mem S p zp ds sp).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflSlow6_1p.Fd S p zp ds sp) mem S p PBL).
Local Abbreviation RZ := (DeflSlow6_1p.RZ ROM mem S p zp ds sp).

Let HL : ZRH6p DSLOW_FRAME6 mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6_1p.HREGS S sp).
Local Abbreviation DI_eqst := (DeflSlow6_1p.DI_eqst ROM mem S p zp ds sp).
Local Abbreviation LOC := (LOC4 sp).

Lemma LOC4_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  unfold LOC4. split;
    (eapply (cell_agree_out DPImg.psegs _ m1 m); [exact HAG | intros x Hx Hin; eapply out_GDo; [exact HH | exact Hin | lia | lia] | lia | cbn; lia | assumption]).
Qed.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S sp _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

(* [comment removed for export] *)
Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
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
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P21 := fresh "P21" in let P22 := fresh "P22" in
  let P27 := fresh "P27" in let P20 := fresh "P20" in let P23 := fresh "P23" in let P24 := fresh "P24" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P21 & P22 & P27 & P20 & P23 & P24 & P26).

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
          | H1 : DeflSlow6_1p.DI _ ?mem ?S ?p ?zp ?ds ?sp ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp HH m1 M1 X a bs H1 ltac:(lia)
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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _);
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

(* [comment removed for export] *)
Lemma le_bytes_sx32 : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof using . intros x. apply Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.
Lemma sx32_cases : forall a, 0 <= a < 2 ^ 32 ->
  (a < 2 ^ 31 /\ szwrap 32 a mod 2 ^ 64 = a) \/ (2 ^ 31 <= a /\ szwrap 32 a mod 2 ^ 64 = a + 2 ^ 64 - 2 ^ 32).
Proof using .
  intros a Ha. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec a 2147483648).
  - left. split; [lia|]. rewrite (Z.mod_small (a + 2147483648)) by lia. rewrite Z.mod_small by lia. lia.
  - right. split; [lia|]. replace ((a + 2147483648) mod 4294967296) with (a + 2147483648 - 4294967296) by (Z.to_euclidean_division_equations; lia).
    Z.to_euclidean_division_equations; lia.
Qed.
Lemma sx32_u64_ge : forall a q, 0 <= a < 2 ^ 32 -> 0 <= q < 2 ^ 31 -> q <= a -> q <= szwrap 32 a mod 2 ^ 64.
Proof using . intros a q Ha Hp Hle. destruct (sx32_cases a Ha) as [[? E]|[? E]]; rewrite E; lia. Qed.
Lemma sx32_u64_nz : forall a, 0 < a < 2 ^ 32 -> szwrap 32 a mod 2 ^ 64 <> 0.
Proof using . intros a Ha. destruct (sx32_cases a ltac:(lia)) as [[? E]|[? E]]; rewrite E; lia. Qed.
(* [comment removed for export] *)
Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ltail_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart X (ds_strstart X + 1)) (ds_lookahead X - 1).

Definition ltail_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrP.f_deflate_slow + 0x80c)) : word) else ((waddr! (AddrP.f_deflate_slow + 0xa8)) : word).

Lemma ltail_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x84)) : word) m s6p_rom) (mkst R (ltail_pc X) M s6p_rom)
    /\ DI m1 M (ltail_st X)
    /\ HREGS R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl Hav. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  apartF 1%nat 6%nat A16.
  unfold ltail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run 12%nat [true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)] NoPins
      [(35%nat, 2 ^ 63); (36%nat, 65537); (37%nat, 65537)]
      [strm; ds_strstart X; ds_lookahead X] X.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart; KLookahead].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold ltail_st; st_close idtac|].
    split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 12%nat [false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] NoPins
      [(35%nat, 2 ^ 63); (36%nat, 65537); (37%nat, 65537); (38%nat, 2 ^ 32)]
      [strm; ds_strstart X; ds_lookahead X; cs_avail_out (ds_strm X)] X.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart; KLookahead].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold ltail_st; st_close idtac|].
    split; [hregs_via HRG Hfr|]. split; [intros E; exfalso; exact (Hnz E) | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <? 262 then ((waddr! AddrP.f_fill_window) : word) else ((waddr! (AddrP.f_deflate_slow + 0xec)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0xa8)) : word) m s6p_rom) (mkst R (head_pc X) m s6p_rom)
    /\ HREGS R
    /\ (ds_lookahead X < 262 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0xb8)) : word))
    /\ (262 <= ds_lookahead X -> getr R 10 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrP.f_deflate_slow + 0x5b4)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrP.f_deflate_slow + 0x5bc)) : word) else ((waddr! (AddrP.f_deflate_slow + 0xc8)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw flush -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0xb8)) : word) m s6p_rom) (mkst R (fillr_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_2p ()) [] "#/y]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spf2f1f0O:g006fS1D!sM%2spf4O3g008;S1E!tO%8US1Ff5g009\S1GQ!uY$:?S1HQ11Q!u@%IO1S1Jg00:]S1Kg00;9S1LQ15Q1JO2dO3O2g00;\S1Mp,5flushO1!t7$<fS1Ng00=AS1Og00=]S1Pg00>;S1Qf3O1O2Q1OQ!s2%g00?^S1RQ1H!vk/Sg00@;S1T!uV$O1O2S1UO2O2f3Q!v+I6f5f4O:Q!tY$A[S1Vg00BbS1W!t9'!s%%1!s+1!s%2!sM/!ti&XO1S1YO1S1ZO1!s$,S1[!s5/!s9%\!t:7!s/%[O1S1]!sW3^!tk:!sO4_g00Co!us:O5S1`!v=1Q1Rg00EAS1a!vq&!t8$!xY$bO2S1cf6f5O;!vN%FfS1d!w+G7f6g00H8S1ef5!x<$IXS1f!s2&K6S1g!s2&LTS1hf5O1O=Q1NQ1Eg00N2S1iQ1Tf5O1Q!xZ,3!sG%Q1ig00NPS1j!sG%j!sG-EQ1iQ1a!s?%!uI'O3O2O2!zW$P3S1kQ1>!s%$Ng00PMS1lQ1Wg00QVS1mp,2fxf:Q1GQ1<!w<1!x~5!s8/!~<$n!wT1o!we3pQ1KO3S1qf8g00R]S1rO5Q!tD'0g00SnS1sf7O1f8Q1rO5!ul&!}m-0O3S1t!v&'=Q1Ff0!t}$5!t}'4O1S1uO1!t;&vO2S1wQ1MQ1Qf7!tY$3Q16Q15O1S1x!w:%UOS1yg00UoS1z!tX$W<S1{Q1xQ1vQ!s/&!t3+1!t3&|!t3&g00W\S1}Q1xO1S1~O3O3S20!w9$X<S21O3S22!u#,2f1O2S23Q1Ff<f1O2O3!#5:$i201rpB1120!wz%i211RpB0121O2f0Q1VQ1WQ1\Q1^Q1_Q!{65cf8f7!zo$Q!zjI:f9Q1ef8O1Q1f!s,%g!s,%hf8!zV,!yo$T!s?%!zQ6Q1j!sB%!zL78!zL7!tpM;f:Q1ef9!tp%!s,$g!s,%hf9!tp49!tp>9!tp;9!tp5Q!|7-Q!|2$!zg+>Q1qf<Q!z{1Q1sf;O1!s>&!tG&!zf/!zA';!zA'xQ!y&+!xy%@!xy/!xt/!xo/!vQH=f<Q1ef;!vQ%!s,$g!s,%h!tN$!vQ1<!vQ><!vQ;<!vQ7!s{-=!s{>=!s{;=!s{3!wL>BQ1qf@!wL6?O1!s>&!wL>?!wL<D!wLG!u\'?!u\>@!u\;@!u\5!s]-A!s];A!s]1!v9>FQ1qfD!v96CO1!s>&!v9>C!v9<H!v9MjfC!u>;D!u>1g00X\!#5+CFfEf=O<!#:T$YgS24!sY/fF!sR'fEO8!sK%[8S25Q1W!sB%fEO4!s>%\HS26fEO1!s5%]eS27!sM'p!sM,_4S28!tY+fF!vO$g00`AS29!sz%g00aKS2:!vj%29fFg00bYS2;p,1pO1Q1cO3!#E2$clS2<!uy$A!sw&0O1g00dES2=Q1@O1S2>O3O1S2?Q!sP'!w6$1Q!s?%!#8o&21x!w@$!w>$!s$,!tP$!v21G!v2+F!v2$Q!v,%!s=$fF!u^$Q26fF!v$$Q!u{%G!sV&!sC%!uv-G!u[+!sf$Q!ul-GQ!ug3Q!u;/I!u;4!u65!{2>KQ1qfI!{26HO1!s>&!{2>H!{2<M!{2F!vo2I!vo+H!vo/J!vo$I!vo+I!vo/J!sV$I!vo5J!v^+J!vo3J!voAL!voH!tl'K!tl$J!tl+J!tl/K!tl$J!tl5K!t[+K!tl3K!tlAM!tlD!x[>OQ1qfM!x[6LO1!s>&!x[>L!x[<Q!x[G!vM$M!vM$L!vM+M!vM/N!vM$M!vM5N!v<+N!vM3N!vMAP!vMF!tW$N!tW/O!tW$N!tW5O!tF+O!tW3O!tWAQ!tWB!w|>SQ1qfQ!w|6PO1!s>&!w|>P!w|<U!w|G6fP!v8/R!v8$Q!v85R!v#+R!v83R!v8AT!v8D!tK'!~{%R!tK5S!t:+S!tK3S!tKAU!tK@!w[>WQ1qfU!w[6TO1!s>&!w[>T!w[<Y!w[G!v+$U!v+$T!v+5V!us+V!v+3V!v+AX!v+B!t61W!s}+W!t63W!t6AY!t6>!w:>[Q1qfY!w:6XO1!s>&!w:>X!w:<]!w:G!uo-Y!u^+Z!uo3Z!uoA\!uo@!sh$[!sy3[!syA]!sy<!vh>_Q1qf]!vh6\O1!s>&!vh>\!vh<a!vhG9f]!uZ3^!uZA`!uZ>!sf$_!sfAa!sf:!v@>cQ1qfa!v@6`O1!s>&!v@>`!v@<e!v@Ia!uGAd!uG:fV!#QxIdfcQ1efbO1Q1f!s,%g!s,%hfb!#Qx%g00dgS2@Q1Wfdg00f0S2A!tc'HQ1!#dw$g>S2Bg00g]S2C!s8$h<S2DQ1iQ1efcO1O2g00iTS2E!s:/O7!x%$!t'+jlS2F!t''SQ2B!s%$CO1O1S2GQ!sw&f!sc%Q!sr&f!sr9l8S2H!sr-!se+g!se1g!se-g00mDS2I!sj'nUS2J!sj%!vZ&1SQ1h!sX$6!sV%oaS2K!sV$!sH$!sD'!#LO$110S2L!sA23!sA%2HS2M!wlGefd!sa':g013^S2N!sE$!ve&!ux&!u@&!sQ'5O!#<&'!~c@hQ1qff!{I6eO1!s>&!{I>e!{I<j!{IG!ws$fQ!yg3!xd'!wx'e!t6$!wx+!s5&!x_/gQ!yN0!yA-f!yA1f!s`6!y<:!s`0g!s`0I!s`&!y27f!y2&Q!y,%g!xj+f!y,&Q2L!s<2!#5W$!x{Hhfg!s\':Q!xv-f!xv%!s,$!tz$!sL'!xv2!um'h!vO<g!vO1g!vO3h!vO<!s`0g!s`0I!s`&!vO7g!vO1h!v9+g!vO-!s<1!vONifh!s\'!vO0g!vO%!s,$!tz$!sL'5!|EHlQ1qfj!|E6iO1!s>&!|E>i!|E<n!|ELj!x0<i!x01i!x03k!x0<j!x01j!x03k!x09j!x01k!wr+j!x0-!s<1!x0Nlfk!s\'!x00j!x0%!s,$!tz$!sL'5!{W7l!uk<k!uk1k!uk3l!uk9k!uk1l!uU+k!uk-!s<1!ukNmfl!s\'!uk0k!uk%!s,$!tz$!sL'5!zsFpQ1qfn!zs6mO1!s>&!zs>m!zs<r!zsLn!wL<m!wL1m!wL3o!wL9n!wL1o!w6+n!wL-!s<1!wLNpfo!s\'!wL0n!wL%!s,$g!s,%!sL%5!z70!u/$p!u/9o!u/1p!tq+o!u/-!s<1!u/Nqf!s\+!u/0o!u/%!s,$g!s,%!sL%5!ySDtQ1qfr!yS6qO1!s>&!yS>q!yS<v!ySG!vh$r!vh9q!vh1s!vR+r!vh-!s<1!vhNtfs!s\'!vh0r!vh%!s,$g!s,%!sL%5!xo-!t_$t!tI+s!t_-!s<1!t_Nuft!s\'!t_0s!t_%!s,$g!s,%!sL%5!xGBxQ1qfv!xG6uO1!s>&!xG>u!xG<z!xGG!v@$v!v&+u!v@-w!s<+v!v@Qxfw!s\'!v@0v!v@%!s,$g!s,%!sL%5!ww+Lfx!tD+w!tDQyfx!s\'!tD0w!tD%!s,$g!s,%!sL%5!w\@|Q1qfz!w\6yO1!s>&!w\>y!w\<~!w\GLfz!u}+y!u}Q|f{Q1hfz!u}3z!u}%!s,$g!s,%!sL%5!wA&!t+H}f|Q1hf{!t+3{!t+%!s,$g!s,%!sL%5!w%=p+01AQ1qf~!w+6}O1!s>&!w+>}!w+;p+01C!w/G!ukGp+01@f~Q1h!t?$!$8f$151S2O!sA$O1Q1N!sn&!s6+Q28g016FS2P!s}:Q1hf~O1O6!u~$!s`%!xV%9!s3$g017YS2Q!sS&!$3l4uO1S2R!uy$!s$$S2SO2S2TQ2SO!#WR2p+01B!#b6@!x<,!u<+f!s0+g!s0+h!s0&!xHCEQ1q!wM$!xK5!t[$O1!sD,!xQ=!sQ&!xT=G!xTC!s@%f0Q!wt%B!wt2C!wt'Q!wo?!tU'!wr$D!s^%!wr-CQ!w<=E!#fLB!tZ,D!tZLC!tZ'E!s^%!tZ-D!tZ>F!#d#>!xn1D!xn+D!xn+D!xn+D!xnEI!xn&G!xn9F!xn%G!xnFF!xn?K!xnK!w,,F!w,LF!w,'H!tz$!w,/G!w,>I!#h-B!tHEG!tH'I!tM$!tH/H!tH>J!#ey<!xM1H!xM+H!xM+H!xM+H!xMEM!xM&K!xM9J!xM%K!xMFJ!xM?O!~=M!vsEI!vs'K!tF%!vs-K!vs>M!#inAp+01L!sf>N!#in:!wY1L!wY+L!wY+L!wY+L!wYEQ!wY&O!wY9N!wY%O!wYFN!wY?S!wYM!v9$N!v9>Q!v9IO!v9+O!v9+O!v9+OO1O5g0186g018QS2U!t%$O1g01:0S2V!s5&f>O3Q!sC/;K!s5&RO1Q!sM%RO1f?O3!s4-!tZ3R!tZ+R!tZ+R!tZ+R!wm%!vs%i!#dn'p+01SO1O2Q1U!wA&!sF/f!sF-!$;n6!#TS&!sM-j!sM2g01;fS2Wg01=:S2X!t^&SO!w#$!s5$!sW&1S2Y!t'-g01>YS2Zg01?6S2[g01?VS2\!sA%@6S2]!sr/O2O1S2^g01AWS2_!sA/S2`O2Q2ZQ2[Q!sf$Q!sa%!tF'!sa%aQ!s\%!s<,S2b!t^&OQ1PQ!sl$1OQ2aQ2^!yp%!#;r&!{d?X!{d&V!{d9U!{d%V!{dFU!{d?Z!#E+E!xj5U!xjBV!xjIV!xj9Q2WQ!x`+V!x`%!xQ/!wZ6!sO'!wZ%cQ!x8+!s<$S2dO2Q!w]2d!w],c!w]1!uH7W!uHIW!uHFW!uHKW!uH,e!uH,!s<$S2f!uH5f!uH,e!y}K\!y}&Z!y}9Y!y}%Z!y}FY!y}?^!y}Sf!sy'!w;FZ!w;FZ!w;KZ!w;,g!w;,!s<$S2h!w;5h!w;,g!y[>!tw$[!twF[!twK[!tw,i!tw,!s<$S2j!tw5j!tw,i!y2I`!y2&^!y29]!y2%^!y2F]!y2?b!y2Sg!sy'!vjC^!vjK^!vj,k!vj,!s<$S2l!vj5l!vj,k!xa2!tN/_!tNK_!tN,m!tN,!s<$S2n!tN5n!tN,m!x8Gd!x8&b!x89a!x8%b!x8Fa!x8?f!x8I!vA/a!vAKb!vA,o!vA,!s<$S2p!vA5p!vA,o!}J4!t/7c!t/,q!t/,!s<$S2r!t/5r!t/,q!wHEh!wH&f!wH9e!wH%f!wHFe!wH?j!|ZM!uz7e!uz'!uw,!s9&!ut3!sE'f!sE&!v$&!sx4!sF&!s&$2!sf6g!sfBg!sf,!w#Al!w#&j!w#9i!w#%j!w#Fi!w#?!#|>F!uY2i!uYBj!uY,g01C:S2s!#5C,ep+01!#yI$1i!#uL$p+01m!$-c;f0!$-V'!v6$!t&$7i231z!tr$3ftQ1UfEO6!st,l!$/Y<1U!su0!#zl&!tr0f!t7+!tr0n!$#81!th,!sW$!#w9%!tc&q!#=~+fB!tj/m!$#~2!sN+!st0l!tg7g!t6+!tg0o!#y+1!tg,!sW$n!tg0n!#9[+f?!tg/!#yr3!sN+!st0!u]&g01CV!#etB!$y3$p,2ra!#f%$,2HHO:!zf$!|I$2!$ow$O2S2tQ1O!s3$g01E2S2uQ1S!$ng&!s%/!$wR$2v!y|$1S2wO1O2S2xO2S2yO2S2z!t,,1Pp,1SO2S2{!t<$!$Dx$!$rp;!s+%|O1S2!s'$!#i6$!s$-S2~O2S30Q!t=$31O2S3!~d%Ng01EOS33!|9$!z;&!|3&Z!zL-UO2S34!sf$O2S35!tz/!y/+!s^,F!s^06!s^+7!s^1H!s^3!x7+R!vd$!#?<'!sc$8!sm+9!sm1!$AC%O2S3:!sp'!$AW,2S3;!up&<O2S3=!sd1J!tS3J!}9-!w6-!x%'!#3,$S3>!t]+?!sw/g01EkS3@!yf$!s}-!s8+Q2bO2!sb+A!s_/G7S3B!s_,33!s_$!s8'!|\&2YO2!sg-CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3J!#8A$2zQ3J!#7d?24!#7d$22!#7d721O1!sD,!#7d?2!vE%!#7d826!#pRF!t|%NQ32Q3I!u,A8!u,&6!u,95!u,%6!u,F5!u,?:!u,F!t|&NQ35Q3H!u,A<!u,&:!u,99!u,%:!u,F9!u,?>!u,G!t|%NQ37Q3G!u,A@!u,&>!u,9=!u,%>!u,F=!u,?B!u,G!t|%NQ39Q3F!u,AD!u,&B!u,9A!u,%B!u,FA!u,?F!u,G!t|%NQ3=Q3E!u,AH!u,&F!u,9E!u,%F!u,FE!u,?J!u,G!t|%NQ3?Q3D!u,AL!u,&J!u,9I!u,%J!u,FI!u,?N!u,G!t|%NQ3AQ3C!u,AP!u,&N!u,9M!u,%N!u,FM!u,?R!u,GAQ3Cg01HBS3Kg01IXS3L!#A&$!#nP$Q2~g01JiS3Mfnp!#PG$Kg01L@S3Np-0Q1iQ1}g01L\S3OO1g01MHS3PQ!s3'hS3QQ1if1O2S3Rg01NFS3SQ1i!sE$NdS3Tg01OHS3U!s;'P3S3Vg01PRS3WQ3Wg01Q2S3Xg01QRS3YQ!sQ&Q3VQ!sG$Q!sB$R6S3Z!sB;ZS3[!#g=$SES3\!u,$PO2S3]g01ShS3^g01TOS3_!sA$3O2S3`O4g01U2S3aO7S3bg01URS3c!t27f3O6S3dO7S3eQ2=Q3WO1Q3bO8g01V6!sX,XO2S3fg01VXf0f2g01WJS3gQ1yg01WdS3hO2S3i!x:$yg01XDf0f2O2Q3hO3dg01Y!w9%Pf1O3O4S3ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xs$7i284__p!s4%8S3k!xA'!#>n%f0O!%4:$3l!s7&!s3$m!yk-7!s+$8S3nf0Q31p,1SfKO3i297__arith!tG$9i2:;liafast_de!tk%:Q1KQ!y^-!yL$Q!yT&Q3RQ!y@&Q3T!w;7Q!xz9Q3dQ!xx9Q!xs'YOS3oQ1iQ3`Q!x|%2~O2O3S3pQ!xy$Z2S3q!sG$!yB%SO2S3rQ10Q2wO1O3S3sO4Q3aO7O7S3t!xa,!tF>Q!t'$Q!s~&rQ1<O3S3u!sn'8Q3fQ3j!x6%!x&%!wy%!wq%!wi%!wf+f1!#Cz$f0!u1$!#C1'v!s=&1!s=&!#JI';!#E$$w!#u;&!x'/f0Q2{!x$'!wu%!wf%!$2P&ZUS3xQ1OQ30g01ZoS3yQ3L!#Do$xQ1Og01\:S3z!s;$!#Jv$!tV$~!|t&{O2!sQ'!si%]ES3|!si0Q2ZQ!s9&!#G<,!%D[%S3}O2S3~!t%&!sv%O2Q3KQ!#4^'Q!#H_-Q3Mfop+01_!yy%Q3kQ!z`%<!sM+f<!uc1g01^S!#N\%3HWF!#Wk+!#S-%!%-S+2Q33!s5,!w+-9!#Jg$O2!{@1!{C4g01_iS4!sD$!#5w$2O2S41f1g01`GS42!y[$O4S43!{l[!#4W84O6S44!zgB!|&&g01`eS45!s4$!#5p$!%K3%2S46!|&'bO2S47O3O3S48!{H$!|&,!|#I!s]&!{qKi2;4__x!#:g$;!|#1!|&$2!|&+1Rf1!tp$!|1+!|-+1Rf2!sA'!{}8;!|'+3:!x[/!yU'=O4!yU/i2<1H!s1$<!#Tu$!{U&;Q!|;2Q!|6&!#Pc,!y|$c!|;%49!|;/;Q!|633~!s_/!sT%O2g01aHS4!tG/0!|V'1!#U&3!s85IO1S4;!#Q4,!s$2S4<!tP+!}U,!%Og4!s;-!su%S4=!sx;>!~,0!u,-\!~s/1\Q!~\$4?!~\2S4@f!#_/$b`S4AQ4@O1Q!ux0;Q!u+-4>!vV5!sO,!tB-4?!w#7S4Bf!s6$AQ4B!}w$d:!#[&^!#Yx$!%UY%2S4CQ1O!s6'!w$$4O1S4DO2S4EO2p!#Ht$d!$C:H2Vp+02U!#`V$2TO!$'}%!s0%g!s0+h!s0&!%Cu$!#^'&2V!$j3D!t,$!v=$!#ag,!s8%!$`|,!ss&!$aa8!si4f!si>!$ZW8!si4g!si3I!si,!$Tm5!sT'!$Tp+!sR$!sI$!sE-!$O{%!sB83!sB$!$GqI2!tZ&!se,:!$0p02U!wq+U!wq+U!wq+UO!$pjKp+02Z!#K-%X!#K-8W!#K-$X!#K-E!$$+$!#K-9\!#Y_F!x:'X!yrIW!yr4W!y/6Y!yr?X!yr4X!si9!yr=X!yr4X!yr6Y!yr<X!yr4Y!yV/X!yr1!sB4!yrQZ!tZ%!se,!yr3X!yr+X!yr+X!yr+XO!$qf:!t'$!w0?Y!w04Y!w06Z!w0?Y!w04Y!w06Z!w0<Y!w04Z!vl/Y!w01!sB4!w0Q[!tZ%!se,!w03Y!w0+Y!w0+Y!w0+YO!$rGIp+02^!}z&\!}z9[!}z%\!}zF[!}z?`!}zO\!x{?[!x{4[!x{6]!x{?\!x{4\!x{6]!x{<\!x{4]!x_/\!x{1!sB4!x{Q^!tZ%!se,!x{3\!x{+\!x{+\!x{+\O!$s:8!t%$!vC?]!vC4]!vC6^!vC<]!vC4^!v#/]!vC1!sB4!vCQ_!tZ%!se,!vC3]!vC+]!vC+]!vC+]O!$sjGp+02b!|>&`!|>9_!|>%`!|>F_!|>?d!|>O`!x6?_!x64_!x66a!x6<`!x64a!wr/`!x61!sB4!x6Qb!tZ%!se,!x63`!x6+`!x6+`!x6+`O!$tT6!t#$!uV<a!uV4b!u:/a!uV1!sB4!uVQc!tZ%!se,!uV3a!uV+a!uV+a!uV+aO!$t{Ep+02f!zd&d!zd9c!zd%d!zdFc!zd?h!zdG!wI'd!wI<c!wI4e!w,/d!wI1!sB4!wIQ!v{$e!se-!wI3d!wI+d!wI+d!wI+dO!$u\4!s}%!td-e!u$1!sB4!u$Q!tP$f!se-!u$3e!u$+e!u$+e!u$+eO!$u}Cp+02j!yI&h!yI9g!yI%h!yIFg!yI?l!yIG!vs'h!vW/g!vs1i!sB/h!vsTj!sj$!se-!vs3h!vs+h!vs+h!vs+hO!$vX/!sx%!t_-i!t_Tk!sj$!se-!t_3i!t_+i!t_+i!t_+iO!$vsAp+02n!xR&l!xR9k!xR%l!xRFk!xR>30!xRG!vR$l!vR/k!vRTnp+02m!se&l!vR6l!vR+l!vR+l!vR+lO!$wHPp+02o!vf&!sg$m!tA6m!tA+m!tA+m!tA+m!$bIC32!wk%30!wk9o!wk$!sD&!wkAo!wk?4!wkG!v4J3!ta'h!tE':!vs$O!sB$O!$rt/!s6&!$gzE30!$gz%32!s^%!y3%9!s3$!$d#<33!$w2M!t\%f!s0+g!s0+h!s0&!wuC6!wu&4!wu833!wu%4!wuE33!wu?8!wuC!s@%!$w2&33!w<24!w<L3!w<'5!s^%!w<-4!w<>6!$w2K35!tZL4!tZ'!t_%!tZ/5!tZ>7!$w2K!tZ%f!s0+g!s0+h!s0&!xnC:!xn&8!xn97!xn%8!xnF7!xn?<!xnK!w,,7!w,L7!w,'!vx$8!w,/8!w,>:!$w2c38!tH':!tM$!tH/9!tH>;!$w2I39!xM+9!xM+9!xM+9!xME>!xM&<!xM9;!xM%<!xMF;!xM?@!~=M!vsE:!vs'<!tF%!vs-<!vs>>!$w2D3=!sf>?!$swG3=!wY+=!wY+=!wY+=!wYEB!wY&@!wY9?!wY%@!wYF?!wY?D!wYM!v9$?!v9>B!v9I!%27'3!%27'3!%27'3@O!$w2$eSS4F!#=/B!#rx7Q2G!#~u$g01fkS4Gg01gVS4!s?$!%b/%!s%/GO1S4IO1S4JO1S4KO1S4LO1S4MO1S4N!$$4%!$$#$8O1S4OO2S4Pg01gnS4Qg01hSS4RQ1iQ4HQ2[Q33g01i2S4!$QZ$SQ3gQ1!$-|$Q4NQ4O!s7&!so%TO<!$1&3!$$F%!$$A+!$#M?rg01iTS4U!$#1%!s~%V!#~E%!#~C:Q4Pf0!#|h$O4i2=7!$2u%!s9$=O<Q29!w?%g01j;S4W!u:$ig01jXS4Xg01k4S4Y!s<%O2S4ZQ2Gg01kTg01lg!wu%!wZ$!wz/O6S4[g01nCS4!$%-$iQ1PQ1PO4S4]O4S4^O3g01ncS4!$%a$iQ4^O3!z/%1!$TA$!#ob%g01o@S4`Q1<f0O2S4a!wr%4aQ34O2O2S4bf4f1!&Pk%2S4cO2i2>2Hx!{D$>!s+$2Q1=Q4b!{00!%611!sQ$!{0$!zQ[4I!$/g%4GQ4!s5$!yo+H!$V2,4d!x'&eQ4QQ!yj1Q4S!s^$d!yT'd!ye+!yZf\!sy,UQ!yRFe!yR,!yG4Q!yB'Q4XQ4Z!u+$[Q!xL%fO3Q!xG,f!xG2!#j/&!x8/6!x8%gf6f1Q4c!#4H%!x&/g!x&0G!x&tJ!x&1J!x&,b!wu&h!wu:JQ1b!~\'b!wun47!wmJh!wmOJ!wm,i!wm0i!wm2H!wm68!wm%jf8!wm;j!wm0I!wmtL!wm1L!|q0XO1S4k!wu&l!wu:LQ4k!|l'k!|lukO2S4m!x$Jl!x$OL!x$,n!x$0n!x$2J!x$6>!x$%of:!x$;o!x$0K!x$:!}3$!&U[-p+03L!#@&%!#?|$Fp+03M!&TQ%4O!&UQ$4pO2Q1Mp,1S!#Xj&!sU71S!sU&q!sU$Q!%K^1;O1S4rO1S4sO2S4tO1S4u!st>HQ2RO1S4v!s|&w!s|&!$eW8!$aP'}!#7N$xO!$6A/yO2O1S4z!t>@12!$f8$4{O1S4|!tF&}!tF:!$7k'!zx$~O1S50!t?+51!t?$52!t?A1Q4~!sV%3!t<%54!u\=!t?$!$8t0S55!t6%6!uODu!sV%7!t6&8!t6%1!$j;4!s%12w!t>/!tF,9O1S5:O1S5;!x2A|O1S5<!tD&=!tDJ!s%~!s%:59!u^7!s$qS5>O1S5?!wrAZO1S5@!vO&A!vO,!$?#':!sv,BO1S5CO3!ss;50O1S5D!ss&E!ss%4dO1S5F!&\/&!s$'!#L\@O!#L\%M!#L\8L!#L\$M!#L\E!&E4;p+03!&E7F!ub/OQ!#4KAPQ4qO2Q!#3p6PQ4wO2Q!~s7PQ!~U$!}u7PQ!}Z$!}$7PQ!|e$!{x7PQ!{b$!xj7PQ!xT$!x54PQ!ww$!wo7!sg1Q!uY=Q!uY=Q!uY=Q!uY=Q!uY=Q!uY=Q!uY:Q!uY9!zHAS!zH&Q!zH9P!zH%Q!zHFP!zH?U!zHRS!wL=T!wL=T!wL=T!wL=T!wL=T!wL=T!wL:T!wL;!se1U!u<=U!u<=U!u<=U!u<=U!u<=U!u<:U!u<7!y`AW!y`&U!y`9T!y`%U!y`FT!y`?Y!y`RW!w/=X!w/=X!w/=X!w/=X!w/=X!w/:X!w/9!sc1Y!tw=Y!tw=Y!tw=Y!tw=Y!tw:Y!tw5!x~A[!x~&Y!x~9X!x~%Y!x~FX!x~?]!x~R[!vj=\!vj=\!vj=\!vj=\!vj:\!vj7!sa1]!tZ=]!tZ=]!tZ=]!tZ:]!tZ3!xDA_!xD&]!xD9\!xD%]!xDF\!xD?a!xDR_!vM=`!vM=`!vM=`!vM:`!vM5!s_1a!t==a!t==a!t=:a!t=1!wbAc!wb&a!wb9`!wb%a!wbF`!wb?e!wbRc!v0=d!v0=d!v0:d!v03!s]1e!sx=e!sx:e!sx/!w$Ag!w$&e!w$9d!w$%e!w$Fd!w$?i!w$Rg!uk=h!uk:h!uk1!s[1i!s[:i!s[,!vFAk!vF&i!vF9h!vF%i!vFFh!vF?m!vFRk!uN:l!uN,g01o!%<K$!$qE52Q12Q4rO1S5GO1S5HO!&|V-2S5I!sP$!%D,'!#YM75H!#Q|0JO1S5KO2O2g021@!t^$!#a='+03kp+03RO5g022X!$;J$3l!#Y764{!s{,LO2S5MQ4J!ve&k!#sm$23`S5N!$fo+P!tC$4BS5O!v/$i!sA/3S5Pg024eS5Q!sY0S5RO2Q5RQ1yQ5OQ5P!x{@4!%<%%4!%<%4yQ1=g025BS5Sg025`S5T!u#%41O1Q5BO2S5Uf!~E$!'7a1!#Tk$!s22!s++!'7Y/O1S5V!s51W!#Tr%X!tR%Q5Q!tE-!uY%Y!tA7!s+$!ss3Z!ss&[!'9V9!sa%!'9,25\!s]&]n010!s#$20000!s401!vV,!|5@4!s|%!|594!%?;D1Q!xY$6=!su&0!wD&g026_S5^Q33!s@2Q1OQ5B!s;,O2Q!x&+!sJ'S5_O3Q5U!y>$!sj-2!sj7!%SHD4!%@[%4!%@=$S5`!yb3Q5Sf2Q3hO2Q!xI55!xI+aQ5[Q!w>3S5b!wA5!%AOE4!%AO>4!%AO9S5c!wD0!v9+3!w?,7CS5dg027dS5eg0292S5f!~^%45g02:>S5gp+047g02;HS5hQ1iQ1{!}|$1S!s0%Q4t!s9'!}w'!s=$!t<%4O1Q1}Q1iO1O3!s$%g02;eS5i!s0$=2S5j!$$U$!sR%g!s0&g02>ES5k!s5,?kS5l!s5&O4g02AQS5mO4S5nO3S5og02B[g02CiS5p!$#}6!s%X4NO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:Q5LQ4JQ!uG/!s@%;O1S6<O1S6=O1S6>O4S6?Q1{Q!x8$E7S6@Q21g02FES6AQ5pQ!sT%Bg02G7S6CQ1PO1O4S6D!s\%Q6@Q3hg02HES6EQ6>Q6CQ5BO1S6FO4S6GQ1}Q5eO1O3S6HO3S6Ig02I7S6J!yI'Q!#8^,!x<%!s0'f8g02JGS6K!y12!%7x$i!{O,f0O3!zu$3!#t'%1!%5W@!#s+?`g02JeS6LQ3`!#r~A!tB$7S6M!tb+f0!tZ%1!s>$Nf0!ts&6O1O1!#sP$!s+$:g02KLS6O!uN-!%/_%RQ4OQ2[Q4JO1!}K$6!#;U$KlS6Q!sU-6P!%8?b!u}AQ!$-H'5BO2S6R!v'&S6S!%-G+!t$:!%=M,!%0^9b!tMH!%8+'0!#j0$3!%8v+6TO8!%85O33f0!uA&UQ1NQ3mf2!#A}+P!%>W$3f!%85-:O1O2S6V!wM%W!#6,'!#63&!%8@+1O!xW,Q1UO2!s5,f2p+042!%/F0O3O6O8Q1kQ3P!':0$6XQ6X!#7q&?Q6XO1S6Yg02LOS6Z!|<&6!#s=$g02MUS6[Q!#6h$8Q!#6cU5!#6c4Q5iO3Q!#6Y'!$E;'!s0$!#6T$!s0$l!s0&O4Q5mO4S6\Q6:O2Q5LO2O1Q4JO4g02N_S6]Q6Xf0O2S6^!#FZ%ig02OAS6_f0O1Q6[Q6\Q6>O2S6`O3O2i2?2bs!w~$?O2eQ!#9Q+Q5nQ6?O4eQ5dQ5eQ5oQ6DQ6Hf4!~l&6[!sI$BO2!s1'!#4]%2O3!so4D!so1!#4V'f0Q33!sf'>!sq,FO2!t]6GO4eg02P>S6a!sq%O2O6O6O6g02P_S6b!sU/!#60%?Q6IO3O4S6ceQ6cg02QlS6!tY%!t,'6Q6\O3S6e!s['G!s/'!#6w'?!#6Y-fO3S6gO3S6hf0O4Q!tG+6!v~$hO4S6ieQ6ig02S@S6j!#K--49Q4pO2S6k!#pq<49Q4qO2S6lQ4uO3S6m!sG6wO2S6nQ4zO3S6o!sG6}O2S6pQ52O3S6q!sG554O2S6rQ56O3S6s!sG68O2S6tQ5;O3S6u!sG6=O2S6vQ5?O3S6w!sG6AO2S6xQ5CO3S6y!sG6EO2S6zQ5FO3S6{!sG5!#vv%J!#GN$6|O2S6}Q!'ba0S6~Q3NO2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2fYQ6jQ6mQ77fU!s1$oQ76fQ!s1$qQ75fM!s1$sQ74fI!s1$uQ73fE!s1$wQ72fA!s1$yQ71f=!s1${Q70f<!s1$~Q3Np+043Q1KO4!s$5!u[,!xr$Q!#3`'9!#3`V6!#3`C6!#3`'6!#3`'6!#3`'6!#3`+78Q6:O2S79!zR16l!tu&78Q5pQ6;O1S7:O2!sL2n!sL+g02S[S7;Q6:Q6CQ4yO!wZ$<!sY4p!t#,!sT+51!sT%=!sT4r!sT75!sT%>!sT4t!sT,6CQ5:O1S7?!sL4v!sL1>O1S7@!sL4x!sL-F!sD4z!sj04dO1S7A!sL4}!sL-B!sD&3NO2!s$5S7BeQ7Beg02TiS7CQ78!{s&{Q4Y!#7|$V7S7DO2S7EQ!$DB$7DQ4OQ6:O4Q1{Q!s=/1SQ7!s=64vQ7<!s=6|Q7=!s=553Q7>!s=67Q7?!s=6<Q7@!s=6@Q6F!s=6DQ7A!u-6JQ6BO4Q1}Q7E!{D,!s$/S7FO3S7GeQ7GQ6jQ1NQ2{Q33!$4>?!s%~!s%C5JO1S7!#[B/!s$uS7IO1S7JO2S7KO2S7L!zD$!%r0&4tO2S7MQ33Q4tQ!sM%NO2S7O!sM&4C!v`$!#3r%4kO2S7PO2S7Q!sn0!#4,$7!}5%R!#Qt+7!#^2%1!ud$O1S7SO2S7TO2S7U!#7N%VO2S7WO2Q6jQ2{Q7K!%RI21p,1Sp+024O!%RG/!#HSb!%X=J!#H^,!v@%X!%X:OS7Y!#G-&vQ33f1!sl$!#FJ4S7Z!%Wg'!ud6O4Q6jQ7OQ7W!s/$MQ7N!%\fy!$BiD2SO2Q3^!#Nf-d!%S+J3]Q3^g02WE!v|&!$Cd%sO2O3S7[!v{R\!%`z/2S!%`z&!zX&2Qf1!t&$S7]!w<9^f0Q2y!$qq'8!y{q!%`iW!v4$!%W#U7[Q4UQ!z^T_!%_u0f0!%Vb&33Q7]!zm<`f0Q2t!vW;!zn&QQ7VQ6jQ4CQ7P!~824E!$KR'+01V!w?~!w?S!zP%DO2!wGR!#32$4m!wGRa!wG4!tJ$2!#35$4k!wF9bf0Q4C!va>!wI&UQ3N!s/$RQ7T!wI2!#SD'9!#SD0!%|?$45!wZ7!wWY!#Wb-!#6mKS!wH+S7c!vlCQ1iQ6U!#6a%S!vR1!#[U'9O1f5O2!vE2!#Hk+!#:u-g02WhS7d!#Ha%:!#HaV7!#HaC7!#Ha'7!#Ha'7!#Ha'7!#Ha,eQ69O2S7f!}Q&f!}Q$!#Y@%!#<y&7dQ7eQ6;O2S7g!sO&g!sO><O2S7h!sO&!#=y$!sO9=O2S7i!sO&!wb&2!#F4,S7jeQ7jeg02Y2S7kQ7e!#E{%4RQ1iO2S7lQ4\!$V6%69Q7JO4S7mQ1{Q!s@0;!s@&n!s@4<Q4kO4S7o!s@4=Q7SO4S7pQ1}Q7lO1S7q!#DG+rO2S7seQ7sQ6jQ!#8{'1P!wL,!$rW'!s0$!wL%9!wL+9O1Q2Cf0O6S7t!uy&tQ1HQ5GO1S7u!uv%v!z&$!v[%!t2Z!&@_&O6S7w!t7&wQ1HQ7HO1S7!%p+$7y!t7%S7z!t:_G!t5%{!t5&{Q!t,'|!t,'}!t,^4I!t,%~!t,&~!t,'8!}I%2S81!#D0$8!s<$3O2!#L<$ZAS84!t5,f0O2Q7ve!~B$2Q6jQ7zQ83!sR%[_S85!tW,!sR%y!sR/}Q82Q1iQ85!tt,!sM%|!sM-!tY$!sM'l!sM/80!sM'!#3&1i!#3,-]=S86!#3,%<!#3,V9!#3,C!w8D!#3,&87!zi%3S88!wB%88Q!za%!z^986Q87!z9-3S89!s_&9!w{&!s_@G!sZ%:!sZ&:!sZF!y3$3S8;!sZ&;!sZ1!#3[,8<eQ8<eg02^HS8=!w&&;!w&W8!w&D8!w&+8!w&+8!w&+8!w&->!#4022CQ7u!#Qn%!s=/!%aL%7x!sB6G!s=84I!s=%!#4o,8?O2S8@eQ8@Q6jg02_WS8A!#bG%:!vo$\g02`eS8BQ1yg02b1Q!#t<$1HQ4xO1S8CO3S8DQ21O4S8EO4S8F!#>V%!~9&MO2S8GQ1!&G''8CO!%sY$S8H!#Blbe!#J:MQ!&$b15LO2!#n>+!#B1H8I!#N2&!&'x%!%v'$!sq$!#B'68J!#Px/6!#Px~!#Px<!un18CO2O3!%yIO!ut'K!#Q$+!%xv&!x<+!ut7L!#Q0/6!#Du3!}u+2ZQ6[Q87!#aS$8M!vp&!t4%Q8M!t5,O2eg02c=S8NQ87Q8DO2eQ1yp-0Q4_Q!zf$Q8EO3S8Og02dHS8P!{70W!sJ0QO4Q!so&QO2!$&v,101eQ8FeQ1KO4g02eRS8R!so/!#?i$!sr$O2S8SQ8EQ1}Q8SO1O3S8TO4S8UeQ8Ug02faS8Vp,2fxQ1Wg02h3S8WQ4NQ1{Q1yQ21!s/&3hQ1}Q1y!si%XO3S8Y!sA$?Q7DO1Q6]Q7D!#o+$1}!s<'!sS%ZQ7FQ7rQ8Tp+04=!#4pP:!#4p4S8[Q5i!#4q+:!#4q':!#4q':!#4q':O!~]$\Q5mQ1p!$/d%;Q1rg02iLS8]Q6CQ5WO1S8^Q1{Q7DQ5p!&Xd%!s4+!'g6&!s9&7:!sB,4I!sP/4J!s40K!s40L!s40M!s4+6!su'6B!s/'>!sO,5s!s]/5t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!u^,?!s/'<!s/'=!s/'@!ty'F!sa,62!sa,A!s/'!uA-65!t7/66!s407!s40!#:X%!y\$3!s$aS8_Q1}g02j[S8`!#EI$6=O1S8a!t?$lQ!#H`'!#HO'!#H>'7p!s/&!#;=-!#e1$7IO1O1S8b!#;J<!sB8G!s=84I!s=9J!s=9K!s=9L!s=9M!s=9N!s=85q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!y#962!s=93!s=94!s=95!s=96!s=97!s=98!s=%!#Bf+!s$cS8cQ1{Q8BQ8DQ1}Q8B!#8b$dQ1}!#:C%8BO2O1S8e!sF'Q!#SI%!s%$7D!#SO$8fQ4RO2S8gQ7DO2S8hQ4\Q!s4$!s/$fQ4RQ4\!sV%!#D7$O4Q4JO4Q6>O4!t&$!#{t$8iO9S8jQ6hQ3gQ4Yg02kgS8kQ3P!$$q$2S8!v2$!s9,Q!sU$O4S8mO2Q1EQ8lg02m6S8nQ1WQ!#;w$3hQ8YQ8Zg02n=S8oQ1p!#;?%!&ly$8[O2Q8TO5Q!$&&&8Q8mO3dQ3ig02oOS8pQ16f0O1Q1!%O[$1!#v<$6f2O1f1f0!$-U&Q4`f3f2O2!s/%1O2O3S8q!#@u$!sI,!#g;$!s/$0O2!sc&6f3O1!sA$!$B0%S8rQ8q!sB&4O1!t$$!sB&g02om!%:j%3f0n20!#?m&12!s-%0i2@2b!$Bf$@i2A2b!&Jq$Ai2B1n!s1$BS8sQ!uR48!+Wt$@!s+$A!s+$BS8tf0Q1<Q1qQ1MQ1pO1S8u!%4|&p!wB%!uR$!sK%!uT$Q1<Q8uO2O3d!$4e%<S8vf4f3!u/&L!$G8-g030QS8w!#Ml%>!#MlV;O!#?z5x!#Mo1!+Sa$!s0'!#?|$;!#?|';!#?|$y!#Mr%zg031\S8{Q8jO1S8|!xZ%NQ1x!ui$yQ!+\j$32fS8}g0344Q7Fg035BO2S8~Q8|O2O2Q21O3S9!$T_&!$Gh'!%Ls5!v%%6KS91!#Di%<Q8zQ8jO4!$JS4!%Nj%4!%Nj4MQ6[Q!u5$7US92!u5%93O2O1g038]S94Q8z!sb$g039jS95!sJ&6O3!$J7%O!$M^/!$L,/!wn+?!wnW<O!#R\B<!wk+<!wk+<!wk+<!#R\+97Q!w[0!w&5A!}=&98!w,2Q!w$+=Q97!w$:?!w$&=!$NU$99!w'497Q!vv%Q94Q97!sv&!vd9!$Oi@!&e8%4!&dr$S9:!t:-5X!s@,O!$Nq?!&e4>!&Ag$O3S9;!$S7=0!xS3A!xSW>!xSD>!xS+>!xS+>!xS+>!xS-<!xSC!'_E%S9=!xS<?Q9<!xS:A!w?&?!w?&>!xS5<!xS/<!sv&!xS3!vS0B!vSW?!vSD?!vS+?!vS+?!vS+?!vS-?Q8|f1!vS51F!#:9$S9@!v\&D!s5%A!#483!v\,@Q9?!v\:!%WD%4!%V~$S9B!v\+1!v\'?!v\/?!sv&!v\1!|%A!&l4%4!&l43!{~%!&l,E4!&l,>4!&l,F!xH+D!xHWA!xHDA!xH+A!xH+A!xH+A!xH+Q8|f3!xE86!x6%C!uK&G!s5%D!xE>C!uI&E!uIWB!uIDB!uI+B!uI+B!uI+B!zk-E!ys:!'f7%4!'eq$S9F!xj+4!ys'E!ys/E!sS%!ys4!vJ47!v;%G!vJ&H!s5%H!vJ>D!vJ&F!vJWC!vJDC!vJ+C!vJ+C!vJ+C!vJ-I!vJ:F!vJ&!+gU$S9J!vJ+5!vJ'I!vJ/I!sS%!vJ0!}=A!&tD%4F!}=9!&t=E4!&t=>4J!wL%K!}@B!x929!s\%LQ!s_3!x,0G!x,&I!x,WF!x,DF!x,+F!x,+F!x,+F!x,-M!x,:!'hr%4!'hT$S9N!v~+8!x,'M!x,/M!sS%!x,2!uh-H!uh&J!uhWG!uhDG!uh+G!uh+G!uh+G!uh-O!uh:J!uh&H!uh&P!uh+9!uh'O!uh/O!sS%!uh-!zmA!&z+%4J!zm9!&y}E4!&y}>4!&y}F!wT+J!wT&L!wTWI!wTDI!wT+I!wT+I!wT+I!#94,!wQ8!'j`%4!'jB$S9Q!vL+<!wQ&!u4%M!u4WJ!u4DJ!u4+J!u4+J!u4+J!yb-R!y#/R!u%%!y#0!uP3N!uP&L!uP&S!uP+=Q1M!#h0$9T!sH,O3S9Uf0!#|X&!su$!s[3!v,+N!v,WK!v,DK!v,+K!v,+K!v,+K!v,-VQ8^!v,+V!u<&}Q8!&Dx%!v2:!%My%4!%M[$S9!sC+f>Q!v&%!%Mu&!{B%ef0O1Q9UQ8sQ!#Ua&5XQ9T!#UY%5W!#UY15X!#UY'9T!#UY/!|r'G!sM$WQ1KQ1L!s2%O2dO3Q9TO3Q6KQ1=Q9T!sQ$!u43!'mq%4!'mS$S9X!u4+@f0!s?,O3i2C1b!x7$Cf1Q5Xf0O6!su5!'+'%4!''e$S9Y!su+?!#3/%!'+#&g03;3S9Z!#3y=R!ss&P!ss&[!#3|3P!#3|EOO1O1S9\!#4#:T!#;8$]!#4&<f@Q6j!z|'!v?-!tS&!'q-/!,6i,@O3S9^!tc-Ff@Q1vO2S9_!tm,N!tm%`O3S9a!tp01FfB!tj%b!ty&!'qW5S9cO2S9dO2f0Q6jQ9^Q9dg03;MS9ep!%ah,4Qf@!|H$!,79$~O3S9fp+04Lf8Q3iO8!sd$aQ9cg03<fS9g!yL$_!}Y0Q!}YWN!}YDN!}Y+N!}Y+N!}Y+N!}Y+g03=DQ8_!vd&h!}c%`f<Q1vO1S9i!|Q$=Q9`O2O6Q9a!{b'\!vn$EQ1=!#Q<$!tg%P!wA%jO!$tY$C!sd'\O2S9k!wL&9\Q9\O3eQ1FfA!tG&lf0O6i2D1A!}>$D!w}%f:f1g03>Nf1Q9fQ20Q3if0O5O2i2E2Hr!t3$E!s+$0S9m!$3<&i2F3Hms!sp$F!~6%i2G4__rc!s4$G!sX$Fi2H4Hinv!s4$H!%vw$n211100001012!#c:%!sF$<i2I3Hf!tA%I!sSEJ2H!,;m$J!sRC!{x&!sL&0!sL-122000i2K1e!u-$Ki2L4Hsok!s4$Li2M3Hfb!s3$Mi2N3Hv!s3%Ni2O5Hpin!uy%Oi2P4Hsc!$wB$Pi2Q4Hsc!%kz$Q!#@15!%'c7Q3h!%'d'!%'5?!%&=-ei2R3Hlo!s6$R!#fE$!%,N,3O1O2g03?_Q1y!%+\+4O!%+\%9nQ2!${Q$i!~R'yQ5Q!vI%Q21O3!%l\&i!#hh$O1S9o!~&%!s@,1f0O3O1!se,!#iV$2!#i@+9pQ9o!sF,!#jA$!sF,g03@;!tC%!#iB:S1y!uZ$S!s+$2!u&&9ppB1!s;$1122!$G?'!%/4$!$IX^!$/B?6R!$V-0!$/w%g03@\S9q!swU3`Q6LQ3]!$J>&9rO6S9s!$JCF!x\$!wt$!wR&Q1PO3g03A@S9t!#6t'!#6z&!$J[+7O1f3!$J[0S9uO!$0<$<O!$uf$yQ21Q9nO3Q2s!$,L&y!#HB@!&=t%4!&=t4yQ1=f1!%3e6!sV,!#;]@!&>->4!&>-E012C!$wV%6!$uS$!$ue1@Q21Q!%,Y%FO4S9v!s@/g03A]S9w!%,x%!%-D%9x!#s>'3S9yO3S9zO3S9{Q!%,u'6!%,u/!z\$!s0'f9Q!%,p-!sB$!%,p06!%,p-S9|!{=&6MQ!%+H,!v8$!x:1}Q!%+F'5O1Q6!~N$~Q6!%8A-!%++2iQ1{Q3Og03BOS:0g03C;S:1Q1ig03CdS:!$FV$3D!%-&$SO2S:3g03E6S:4Q1iQ4IO2S:5O3Q!s\$Q!s<%!$0u&2!s6'CO2S:6O3S:7!zk$E_S:8!$3h$3O!xQ$!%|J'!'6&Z!'5gB46!$Xl+5K!$TJ+:9O7S::!%,sC!%,h[3^Q!'6}%rQ46!$>K'S:;!$Z8,6TO8S:<!$;jG!'6,:f1!uO%2S:=Q1NQ3m!s;%1RQ1Sf!$Ei$:>O2Q!%,j;!'6,+5I!%I0-!#3G'<p+043O5!z8/!%,k+!%,c-6YQ!%,V'7Q1MQ2ZQ79!%'s-Q!%'d+Q!%'_+78Q6>O2O3!}v&?O2S:?!%$s1Q6?O4S:@e!~;-DQ9zf5!sv'!%+P$!%'\%6\!%'\+S:AO3S:B!sx4!%'b,6eQ9vQ9y!'C#$!sg&FO2Q6`!%'U/!s_$9v!s_1!~|+Q9u!#;y'Q6`Q!tG%CO1S:D!sk4xO4S:EeQ!%+@$6eO2S:F!%+C$O6!%&w1!%'Q'9{O3O4S:GeQ:GQ!%+;17Q78O3S:H!sV&9x!s/'vQ6gO3O3S:I!%'}07Q78Q:IO4S:JeQ:JQ!%'x1:!%'x$:K!%'x=:!%'x$:L!%'x$:M!sG6wO2S:N!%'x$:O!sG6}O2S:P!%'x$:Q!sG554O2S:R!%'x$:S!sG68O2S:T!%'x$:U!sG6=O2S:V!%'x$:W!sG6AO2S:X!%'x$:Y!sG6EO2S:Z!%'x$:[!sG56|O2S:\!%'j2:]!$V8$:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2fZQ6jQ:MQ:efV!s1$OQ:dfR!s1$QQ:cfN!s1$SQ:bf!wx$:UQ:afF!s1$WQ:`fB!s1$YQ:_f>!s1$[Q:^!%'u$!t[$p!%QM$!%'jA!xd$!}X$eQ6!%%k3:L!sD,!%&14:N!sD-!%%t3:P!sD-!%%d3:R!sD-!%%T3:T!sD-!%%L3:V!sD-!%%D3:X!uH-!%%D3:Z!sb-!%%<3!xF$!sb'!%%<A:feQ:feQ7CQ7!$Ff$Q7!yK$geS:hQ:gQ6jQ!$z{$!$zZ$!$z?78!#4l$i!$z?+8O!$gR$S:jO2S:k!yn&lO2S:mO2S:nQ!$z5C!$jC87YQ!$ww1!sN2O4S:o!u,$OQ:mQ!$wz0Q7\Q!$tH29!t69_Q!$q@29!t75p!t-$QQ:lQ!$qCGW!t:9aQ!$n45W!t=5q!|#$k!$V_%:iQ:j!$n7::O!$n7/:!$n7$!$Q91S:r!#BS'!#BV1Q:0!#An&2!s+$3!#Ag&GO2S:sO3Q:7O3Q!#Ab[!#@f\!'Q085O6S:tQ!#@I/7c!%G9I!#@F%i2T4__p!#=u$T!v30:=Q1Nf4Q:>O!%G<%!$or/!#@;7!s+$T!w\&P!wP,O2S:u!#@V6:O1f?!wn%6!xj1!$pY9Q7dQ8>!$n~$:v!$a+$:v!$nU98>!$n~$:!$ix%:w!sO><O2S:x!sO&x!$n~98>!$n~$:y!sO&y!$n~5:zeQ:zeQ7kQ8>Q7rO2S:{eQ:{Q!$mK:!$SsC!$mK&:|!tF&|!$e`%S:}!#T-$!s|$!t&Z!$mC,:!$k,%:!$k,';!xV%2S;1!t2_!$m;$;!$z'$Q;2!t,+3!t,'4!t,^!$m;%;5!t,&5!t,+6!t,'7!#79$;8O2S;9O!$l;$4!t0,f0O2Q:}!$l;,;1Q;9!sM$5!tM,!sM$;0!sM/4Q;8Q!$m1-!sM+3!sM/7!$m12!sM+6!$m1CQ!$m+'=!#e$%8[!#dB$8\!#nK$;:!$kt&;!$j'%;;!$ktB;:!$kt/;<!s_&<!$k@B;:!$kt&;=!sZ&=!sZF!$kt%;!#3X$Q;>!$kt;;?eQ;?eQ8=Q87Q8?O2S;@eS;AQ;@Q6jQ!$i'';Q;:Q8EO4S;B!#8t%8GQ!$h6&Q8IQ!$eh17!#:/78KQ!$cB1!sN2O!$cB3;:!$cB$;C!$cB0;C!$cB/Q8N!tq$!$c=,8OQ!$c&'!u6%!$bt%!s1%!$bt3;B!$bt$Q!$bo'!s\%TO4S;DeS;EQ;DQ!$bO+Q!$bJ7!s/0!$bS';FO3O3S;GQ!$b01>Q8xQ5iQ8y!$`r/<Q1rQ!$`m%\O1S;HQ8_!#uK&Q8aQ8cQ8dQ!$Q-,8iO9S;IQ:IQ3gQ!$Ok3!s@$O4S;J!#_,$8lQ!$Of1!tj%!$Oa5x!$Oa%S;K!#[L'8Q;J!$Od$Q!$Ku<Q8wQ97Q8{Q;IO1S;L!$J77Q8}Q8~Q;!xK%2!vL$MQ!$E`B;I!#}x'!$EF92!tD&NO!$EN25!s@&OO!$I<8S;P!$I?8@!#puV=!#puC!&oX'!s0$!#52$=!#6v'=!#{P+;QQ!vc0;MQ!$E{0!vF0>Q;Q!vF0:!vF4;QQ!v>,;Q!s\&!v69!#dA5!$D3/5]p!$DM'O!#ci?>!#ci/!$Ee0!#4E$RO!$H879?!uv4!t+%23Q9AO3S;S!v+<@!sd$!v+-B!yL5?!v+-!$Ba&!v+4!y$0C!y$W@!y$D!&rG'!s0$!y$%@!y$+@!y$-TQ;L!$F?,!v0+!$F6'E!$Il%;U!v9<AQ;T!v9/!#i`,C!#4>%A!#~%$;V!vS+!$F6&;T!yY/T!sv&!vS1!yQ7F!yQ4!,#@E4!,#@9!$CF2!y\%WO!$Eq19EQ;L!$DF,!vL,CQ9HO3S;X!vC<DQ9I!yV0!$>x+!$BD'I!yV/!$>x%!v%4!tH2!$B;&I!wn'Y!tQ<E!z3&G!z3WD!z3D!+~u'!s0$!z3%D!z3+D!z3-Z!yD:G!yD&E!yD&!$+G+!$B;&;Z!yD/Z!sS%!vA0!yB7N!yB4!,#lE4!,#l>4Kf1O2S;\!yN7]!#4+0!wt/LQ;\O3S;^!wk<HQ9O!y>0!$=G+!$@1'O!y>/!$=G%!u{2!sx-I!xe&K!xeWH!xeD!,#5'!s0$!xe%H!xe+H!xe-_!xe:K!xe&!-$E$S;!#~8+!$@1&;_!xe/_!sS%!uh-!xc7Q!xc4!,$&E4!,$&>4!,$&9S;aO!$?u7KQ9R!x:0!$;%+!$>0&9V!x:/!$9S%!uP0!s`%!$94+!$<@$\O1S;bp!$9<,S;c!$<@2!s[2!$1e'O!xxWL!xxD!,$T'!s0$!xx%L!xx+L!xx-dQ;H!x=+d!u<&!$<@&S;e!us2!$8|+>Q!uk%!$8|&!wQ%!$<%$;c!$<%/]Q;!&xZ&5\!$<%2]!$<%';b!$<%=\!$<%,\!$<%$;b!$<%';b!sQ$!tr%!#4Z+!$;g%!$9z&!wY$CS;ff1Q5]!$;e,!$9%,?!z`&!$9%'!$;F?!&^q%4!&^S$S;g!{P4!&^m=9j!{D;!&^a9S;hO!$;76!ug-!tD&!$<d-!$;#-9_Q9\O3S;i!tG09bQ!$<L2S;jO2S;kO2S;l!$:W';kQ!$:R1Rf@Q!$:D$M!$:D,;iQ;jQ!$:?7R!{XWO!{XDO!{X+O!{X+O!{X+O!$J/+!$:2&\Q9iQ9kO6Q;i!$9{&j!w`$E!$9{1Q!#47$!yT%!$9x&jO!v[+j!x8$eQ!$9k$!z{$DQ!$94$S;!s,$!s:$!$90%!s+$!$9$%!s+$H!$7wGI!sLH!$8kcS;n!to$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$QQ5a!uh+<!$8GK21!$8GWU3Hhi!s6$Uf0O1n200212C!u6%2!u?$!s'$i2V2b!$:'$V!s+$Ci2W2F!+gv$Wf0O1Q2<Q5PO1Q5_!td$y!x7$yQ21Q5Sf0Q2!}3$f0!xY$y!$:J%!s;$2!s9,21!s9&n01!tU%!$2:$!t@$!sw/Q5_!sx&!$3\L!'PB%4!'PB4!$3\&!&@a33O!$;'$!$3w6!w'5!'P}E4!'P}>48!$4,JN!st&!&Gt&Q!&J}&!s>13Q5YO2!uE,2!sU'!&Jv$!sX/!u`&!$X[A9!va&7!va92!$7?:7!v8F6!v8?;!$XtC1!uE0!$@+%3S;o!$7S6@Q3hQ6AQ6B!$7',;p!sE0!$7J2;q!$7J,;rO3S;s!$7EZ9|Q9}Q!$6H=!#rs,!'2G2!s?$!'2M%f!s6+!s+/!sB&2Q41O4f2!s7'!s21O4S;t!#s2B9r!#s2B!$@9W!'2m$1Q!,1U$S;u!$@I/O6S;v!#tRZ!%MdD;!%J[&S;wQ44O7S;x!$7P\:t!$6p1!s$%!$6qMB!#uI3!{/$f0!{#&!#6G$if2!}V%!$Bo&S;!%^'$OQ1Pf3O2S;{f4O2S;|Q1NQ;{f6!#SS%!sG$!s@$}Q33f4Q!&>D$!|Y+!s+5!#vL>!zk$7O!#{&%!#|S+!s@,f2f7p+01T!#3]$8!uo$!$7~0:?eQ!$6h/;pQ;rf5Q2<Q:BO1!$4y2;pO4eS;~!sW-!}C+f0Q:C!sW4qO4eQ!$5D&!$5B:;sO3O4S<0eQ<0!$5B%!$52';q!s/'pQ6fO3S<1O3S<2!$555<2O4S<3eQ<3Q!$'C-:nQ!$%H-!$$C-!$#87!#~S,!~[:!}hg!|jE!{v-!#}_$!$?%X;yQ;zQ;|Q33f3!#}L6!z+8!$'A/!yl&:O1f5f:!$&{$!#}7=!#{8&!#{,%!#q]$!#nU?3hQ8XO3S<4!#n7UZO1S<5!#n7G<6Q<2!#n77!s@$O4S<7!#n7:!tj%!#ms/<7!#msM<6O1S<8!#ms><8O!#ms'<9!#msC<6!#msD!tD%:!#ms5!s@%;O!#ms8!u:3;QQ!u20<9!#lBC!tm/!#lB7!te,!#lB&!t]:!#lBC[p!#lB-!#k^=!u:3!#kPB!u:/!#kP7!vy-!#kP%!u:4!v`'TQ<8!#iz,<9Q!#icB!tL-!#iI8!v`-!#iI%!tL2!#iIC!vX$!#iI'!#hZ7<8!#hZ,<9Q!#hLB!vR/!#hL7!vR-!#hL%!u+4!t:+!#h5>;Z!v@0!#fE7!v@-!#fE%!t:0!#fEC!v>$!#fE'!#eJ4<9Q!#e<B!v-/!#e<7!v--!#e<%!tr2!#e</;_!ul0!#cL7!ul-!#cL%!sx-!#cLC!uj$!#cL'!#bT?!uR/!#bT7!uR-!#bT%!tX0!s`%!#bT2ZO1S<<p!#bT-<=!#bTD;dQ<5!t=$!#`i?!t$%!#`i6<=!#`i/[Q<<!#`i&Z!#`i2[!#`i'<<!#`i=Z!#`i,Z!#`i$<<!#`i'<<Q!#`?$[!#`?;!wS$!#`?=!#_}0!sT$!#_}'!#_9F!sX$!#_9';lf0Q!#Zv~!#Zvv!tl$!#ZsGi2X2L!s|%X!#X|&;oO1!#QS5;pQ9yO3S<>!#Pl~!#Pl&!$DdB4JO2!$DaB!#Q+$!#QC@3!+o6%3O2O4f3!#QJ,!s2-O4!#F]Cs!#F]d!#O39:tQ:9!&:7-!sdP;w!$F^:6O6S<?!t#-:<!#P4Ni2Y4__x!#dW$Y!s+$!#PB7iQ;y!#P'+<@!#PD%3!#PD0Q1Nf5Q1Of3Q5KO2S<A!#P4-5O2S<Bf7!s:%;}Q1Of4!$`z%!+Au,<BQ33f5!#PWD!#IW6Y!#Pc14EQ5I!#If+!$aW52f7f<!#P`,:!#Iw/!#P`<9yQ!#PA-!$_++f0Q:DeQ:E!#P1D<>!#P1$CeQ<C!#P129xQ!#O{$D!#O{6DO4S<EeQ<E!#O{j!}p4!$k1+FKQ!$k%&G7!s-&`!s-%HAQ1!/CR&O2Q!$Oh,!~Q+6!$k0/4KO2Q:5O3!~Q&!~Se4!~S$4!~S-4!~S~!~SO<?!~Sy7O6!s|F!#^cEIO2Q6LQ46!$xw1!#]@R!tu98O6!$T#6!#]\SYi2Z4__x4!s4$Z!#4T-i2[4__p!#4n$[!{+9!#4\'4!#4\46Q!#4R06O2f8!#AJ&f6f!#g|$f;Q1Of5!#4Z%6!#4Z%33f6!#Vw<!#4XHZ!#4^-!s+$[f0Q:u!#4g1!+cs,4:!'08$!$Uz55f:f?p+01Wp+02!#im%=!#4~/!#Wwd;FO3S<F!#WwN;IQ<D!$FV:!#4x$G!#WE;F!#WE4G!#WE8;PQ!#u`N!#Ae+n10212C12!#tE%12K1112B!sN$C!s+$0Q5SQ5UQ!#JL$!#v>&i2\3Fn!#tU$\!spL!#oj?0!vW%3!-Vt5p+03m!'Aq$!-VzB!sQ&!#oX<2!#oXBei2]4C18!#E\$]i2^3Ww!%2j$^i2_3P!}^&_i2`3P2!}Q%`!#Fq'01!#Fq7i2a3P2!}d%a!#GFBi2b3P2!s3%b!sSEc3P!#3<%c!sSEd3P2!ub%d!sSEe3P2!%sa$e!sSEf2P!t#%f!#IP6!sR1g2P!#4v$g!sR?!z$%h3MZm!s3$hi2i1T!s1$ii2j3MH!s>%j!s9'k3MP!s9%k!s9'l3MW!s9%l!s9'm3_H9!tL$mi2n3HG!%9b$ni2o3_H!tf%o!u:Ep3_H!w=%p!sSEq3_H!yN%q!sSEr3_H5!s3$r!sSC!sF+!z6<s3_H!zc%s!sSEt3_H!zc%t!sSEu3_H!x`%u!sSEv3_H!ya%v!uwEw3_H!s3%w!sSEx2_H!s2$x!ybEy3Hf!xv%yi2z4ROD!#5j$zi2{4RODS!s4${!s:%!s2%i2|3HIN!t0$|i2}4HOUT!s4$}!ulE~5Hstrm!s5$~!uAD303HPBpB0130!sSE13HHD!sS$1!sSE23HPV!sS$2!sSE32HW!sR$3!sRE42HS!sR$4!sRE53Hsp!sS$5!sS=i362RFpB2136i372Ch!s2$7i382Cp!s2$8i392Cw!s2$9i3:3Hol!s}$:i3;3Hao!s3$;!weD3<4Eout!sT$!|XE3=3Ein!sS$=!ubE>2Lh!sR$>!sRE?2L!v5%?!sRE@2Lw!sR$@!{TD3A4HGOT!vE$Ai3B3HR!s3%Bi3C2HC!sm$!s+$2ti3D2MF!s8$D!tSC!s+$u!sLH!~JE3E3HR!tY%E!sSC!wiC!s+$w!sLHx!x]EF2Zs!tf$F!sxG37!v/G38!sLH9!xJC!v{%i3G2MP!sX$G!w/EH2M!}`%H!x%H!#6xD3I3Hpb!sy$I!syHx!syEJ3Har!sy$J!sSEK3Hsc!sS$K!sS'1!{s<L4El!'>7$3Li3M3Eh!s3%M!xxEN3Ew!sS%N!sS=i3O3HS3!sM$Oi3P3HRZ!s3$P!t/EQ2H!#8E$Q!u>+0!u>;R3Hlk!sS$Ri3S2!#@X$3Si3T3HRG!s3$Ti3U3HDI!s3$Ui3V1X!s1$Vi3W1m!s1$Wi3X2m1!s2$Xi3Y4reg!uY%Yo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ret0_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0x5b4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0x80c)) : word) m s6p_rom)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  ex1. split; [exact Hms|]. repeat split; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ins_str (X : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  set_head (set_prev (set_ins_h X h) (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) (arr_get (ds_head X) h)))
           (arr_set (ds_head X) h (wrap16 str)).

Lemma ins_str_eq : forall X str, insert_string X str = (ins_str X str, arr_get (ds_head X) (update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)))).
Proof using . intros X str. unfold insert_string, ins_str, MIN_MATCH. cbv zeta. dsred. reflexivity. Qed.

(* [comment removed for export] *)
Definition PLR (R : bvmap 5 word) (X : deflate_state) : Prop :=
  getr R 10 = zw (ds_match_length X) /\ getr R 12 = zw (ds_prev_length X).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition prev_st (X : deflate_state) : deflate_state :=
  set_prev_length (set_prev_match (set_match_length X 2) (ds_match_start X)) (ds_match_length X).

Definition short_pc (X : deflate_state) : word :=
  if 2 <? ds_lookahead X then ((waddr! (AddrP.f_deflate_slow + 0xf4)) : word) else ((waddr! (AddrP.f_deflate_slow + 0x1d8)) : word).

Lemma short_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_lookahead X) ->
  0 <= ds_lookahead X <= 2 * ws -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0xc8)) : word) m s6p_rom) (mkst R (short_pc X) M s6p_rom)
    /\ (2 < ds_lookahead X -> M = m /\ getr R 12 = zw (ds_match_length X) /\ getr R 13 = zw (szwrap 32 (ds_match_start X)))
    /\ (ds_lookahead X <= 2 -> DI m1 M (prev_st X) /\ PLR R (prev_st X))
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Hlk Hml Hms0. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160. pose proof (ds6p_match_start _ _ _ _ Hsc) as C176.
  unfold short_pc. destruct (Z.ltb_spec 2 (ds_lookahead X)) as [Hhi|Hlo].
  - run 8%nat [true] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 32)] [ds_lookahead X; ds_match_length X; ds_match_start X] X.
    ex2. split; [exact Hms|]. split; [intros _; split; [reflexivity|]; split; reg1 HR Hfr|].
    split; [intros; exfalso; lia|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run 12%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 32)] [ds_lookahead X; ds_match_length X; ds_match_start X] X.
    clear_aparts. norm_sx Hms.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength; KPrevMatch; KPrevLength].
    ex2. split; [exact Hms|]. split; [intros; exfalso; lia|].
    split.
    { intros _. split.
      - lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end. unfold prev_st. st_close idtac.
      - unfold PLR, prev_st. dsred. split; reg1 HR Hfr. }
    split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma h45c_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0xec)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_slow + 0xf4)) : word) m s6p_rom)
    /\ HREGS R /\ getr R 12 = zw (ds_match_length X) /\ getr R 13 = zw (szwrap 32 (ds_match_start X))
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hml Hms0. open_di HDI. open_hregs HRG.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160. pose proof (ds6p_match_start _ _ _ _ Hsc) as C176.
  run 4%nat NoDirs [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 259); (36%nat, 2 ^ 32)] [ds_match_length X; ds_match_start X] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition hash_st (X : deflate_state) : deflate_state :=
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  set_prev_length (set_prev_match (set_match_length (set_ins_h
    (set_head (set_prev X (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))) h) 2)
    (ds_match_start X)) (ds_match_length X).

Definition hash_pc (X : deflate_state) (str hh : Z) : word :=
  if hh =? 0 then ((waddr! (AddrP.f_deflate_slow + 0x1d8)) : word)
  else if ds_max_lazy_match X <=? ds_match_length X then ((waddr! (AddrP.f_deflate_slow + 0x1d4)) : word)
  else if wrap32 (str - hh) <=? ws - 262 then ((waddr! AddrP.f_longest_match) : word) else ((waddr! (AddrP.f_deflate_slow + 0x1d4)) : word).

Lemma hash_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 12 = zw (ds_match_length X) -> getr regs 13 = zw (szwrap 32 (ds_match_start X)) ->
  0 <= ds_strstart X -> ds_strstart X + 3 <= 2 * ws ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 -> 0 <= ds_max_lazy_match X < 2 ^ 31 ->
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_slow + 0xf4)) : word) m s6p_rom) (mkst R (hash_pc X str hh) M s6p_rom)
    /\ DI m1 M (hash_st X)
    /\ HREGS R /\ getr R 11 = zw hh
    /\ (hash_pc X str hh = ((waddr! AddrP.f_longest_match) : word) -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_slow + 0x194)) : word))
    /\ (hash_pc X str hh <> ((waddr! AddrP.f_longest_match) : word) -> getr R 10 = zw 2)
    /\ (hh = 0 -> getr R 12 = zw (ds_match_length X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q12 Q13 Hs0 Hs3 Hih Hhm Hwm Hsh Hwb Hhb Hml Hms0 Hlz str h hh.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  pose proof (ds6p_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6p_ins_h _ _ _ _ Hsc) as C128.
  pose proof (ds6p_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6p_w_mask _ _ _ _ Hsc) as C88.
  pose proof (ds6p_head _ _ _ _ Hsc) as C120. pose proof (ds6p_prev _ _ _ _ Hsc) as C112.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (ds6p_max_lazy_match _ _ _ _ Hsc) as C192.
  rewrite Hhm in C140. rewrite Hwm in C88. rewrite Ews in C80.
  set (hx := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1)).
  assert (Ehx : hx = h).
  { subst hx h. rewrite (wb_get (ds_window X) ltac:(intros j Hj; apply Hwb; rewrite <- Lw; exact Hj)) by (rewrite Lw; lia).
    rewrite <- Hhm. apply update_hash_sllw; try reflexivity; lia. }
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1) ltac:(lia)) as Rhx.
  fold hx in Rhx.
  set (Y := Z.land (ws - 1) str).
  assert (RY : 0 <= Y <= ws - 1) by (subst Y; rewrite Z.land_comm; apply land_mask_range; lia).
  assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx; lia).
  assert (Epb : pb (ds_head X) hx = hh) by (subst hh; rewrite <- Ehx; apply pb_get; [intros j Hj; apply Hhb; rewrite <- Lh; exact Hj | rewrite Lh; lia]).
  apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14.
  unfold hash_pc.
  Local Ltac hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPrev Y (arr_get (ds_head X) hx); KHead hx (wrap16 str); KInsH; KMatchLength; KPrevMatch; KPrevLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ lazymatch goal with H : DeflSlow6_1p.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
      change (hash_st X) with (set_prev_length (set_prev_match (set_match_length (set_ins_h
         (set_head (set_prev X (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))) h) 2)
         (ds_match_start X)) (ds_match_length X));
      subst hh; rewrite <- Ehx; st_close ltac:(first [subst hx; reflexivity | rewrite Hwm; apply Z.land_comm])
    | split; [hregs_via HRG Hfr|];
      split; [reg1 HR Hfr|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; discriminate HX | split; reg1 HR Hfr]|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; apply HX; reflexivity | reg1 HR Hfr]|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; lia | reg1 HR Hfr]|];
      split; [reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec hh 0) as [Hz|Hnz].
  - (* [comment removed for export] *)
    run 50%nat [true]
      [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
       RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43)]
      [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
      [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
       (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
      [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; 0; 0; ds_match_length X; ds_match_start X]
      X.
    hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
  - assert (Hc1 : szwrap 32 (ws + -262) mod 2 ^ 64 = ws - 262) by (rewrite (szwrap_small 32) by lia; rewrite Z.mod_small by lia; lia).
    assert (Hc2 : szwrap 32 (str - pb (ds_head X) hx) mod 2 ^ 64 <= ws - 262 <-> wrap32 (str - hh) <= ws - 262)
      by (rewrite Epb; apply szwrap32_u64_le; lia).
    destruct (Z.leb_spec (ds_max_lazy_match X) (ds_match_length X)) as [Hlazy|Hlazy].
    + run 50%nat [false; true]
        [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44)]
        [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
        [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
        [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
        X.
      hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
    + destruct (Z.leb_spec (wrap32 (str - hh)) (ws - 262)) as [Hnear|Hfar].
      * run 50%nat [false; false; false]
          [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
          [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
           (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
          [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
          X.
        hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
      * run 50%nat [false; false; true]
          [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
          [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
           (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
          [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
          X.
        hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
Qed.

End Walk.
End FXG.
