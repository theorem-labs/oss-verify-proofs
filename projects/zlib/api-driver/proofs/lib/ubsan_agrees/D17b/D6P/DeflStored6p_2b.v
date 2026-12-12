(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the inlined
   read_buf(strm, next_out, len) of the copy loop (rb1 .. rb4: the avail_in store and the memcpy, the checksum at wrap 1,
   next_in / total_in) and the emit after it (b7: next_out / avail_out / total_out). Kit from DeflStored6p_1
   (                  ). NEW.
              (          , zlib 1.4,                         ): the same blocks on the 1.4 code. len is in s1 (x9) and
   the inlined read_buf keeps strm in s6 (x22); read_buf starts at +0x30c; the emit reloads s6 / s3 at +0xd0 and
   starts at +0xd8. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6p_2b () := KReplay.lz_vm "#$kHC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6P9DeflKit6p2DI!sp`>DeflStored6p_1?DSTORED_FRAME6p!t&o<!t&,!t#q5HREGS!x`25Logic2eq00C8!xXVPropExec4getrK!z/D!{D>1Z!{=/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ8DSLayout6p_strm!w-83and00C56Stdlib6ZArith6BinInt1Z2le!v>@1C!}Cs7ds_wrap!ta>t!sB<3pow!t`t8cs_adler!ubxstrm!xOZ7BitsLib2BR!}L\2DP5DPImg5psegs!#53jFd!wj=mul!vht>ds_lit_bufsize!u=kRZ!txt9ds_wind!zgv7ds_prev!t#xhead!v'y_!wx[!t%@<ds_hash!t+$!#9Y9x00I!#9YU6CatSim6msteps!#:Ebmkst!zn`6Segs6p7s6p_romC<!sr^?!#=7/2b3FXG4Walk6rbb_pc!#B|;4bool00!#4xY9!#;6$Tac6reg_inK!t6<list!#=,3!sF31K!tvA2!#6pa6BR_out!#=/b;dsl_scalars!src:dsl_arrays!|Zg9TreeM!s0$tree_len!tqd9dsl_pendA!spZ6MemRel9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!v<$ing_bufC!#C57notK!#M8B2!v5a5cell!x[d8p!#;,%!t}<3na!~$?!sE$!#E6g6ZIface7arr_len!sysget!#Hpeprev!smfhea!{7\Z!#4E&z!#4Ed!sr'9zsl_inpu!#;&`<DeflBlkApi6p8zsl_outA!#Cmi6RZmisc!stj3CST!ubm5rod!#S{a!ti-GDo!#Hf<sub!#3z75proj1!tQ`:TreesRod6pAtrees_rod_clear!uSb!vK0;got6p!s~%!uA=2!~_n3ar!#O}t8cs!|A&!wr<ad!#Mw<6of_natC!#8u;length!u,t:cs_out_!#KHv<cs_avai!~V$!xI86eq_ind!|8j<region_fact!#5Zc6zp!#D\^!sm'5zp_in!sl[!}8'@!#A'$!}7$apart!~7k3!#aSb!sr-9trod_ok6pI!#_f<0I4!{h&9micromega:ZM!s1';!{}%!tT$!#g}=!#JO$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#P%=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#gp72eq!#QcC1!t:A=!t:0C!zh<4find!v^E!w%F7!#YE8or!#UV[!#4L'5tr_lo!slghi!slc8tr_sde!#DGa<DeflSlow6_1p6wf_lbs!#3s?3!sD@!|ZF5!t~k2p4hide!sum6hidd!#N?X!#=:59dsh_flush!swj8!#;a%i!|S6;ZifyClasses;rew_iff_rev!#?r2Peano2lt!siB5mkrelI!#RZ?!#qL34Znat5Nat2Z6inj_lt!#64H5!#D9;3fs!#B+,5Lists7ListDef3nth!#9b<prod!#{Ra!#I1/3ZRFK!t<A1!u==snd!#w3@;bv_unsigned!u'm5zrh_O!svm6zrh_HD!swrPV!uhrW!#h1x7NZF_rng!#Ld<eqb!#iTyF4!tH$!#X;fstate!#_h`4cell!t[h!#zV$;!vRZ2DP2Zd4DS6p9ds6p!#}/@8eqb_spe!#m;<7reflect00K!#3{96Forall02I!v_Z!#m_$8sidecond!#?x[!so+c_deno!#N{Z!#o?+3mkE!#4o<app!t0d6NoVals!#@<l3dfF!#Txs?ds_dyn_ltree_fc!t/|d!t/'!x$dF0'K!zMj5!soZ!$2/,4e!#LU$!t`j1K!$>K?5Instr;branch_!sX&!u:j!tIU!#o@a<cell_read_a!#\488!#\4$_r!#B8H1!#_k<modul!#eD<9mod_small!#~|_3rd!#[XZ!$8r-ed!#s[C1!$Dc:?!s<26BvBase=bytes_le_to_ZK!#Qy?!#ZI/2!wAD5Psatz06!sOK!sxL4!#Ms=3Pol!$>'A3!u\N!#W,F!#Sn85False!#<1D1!#;@`9scs!#;Ai=!t`%_of_rev!#XV73a!#3_n3!u%d7pins_okI!t`j0!#TeD4!}~fvv!upd8vb_go!#?-Y!#=/2;LmatchModel8wb_range!t#tp!t#'!v_d3vf1!v`ef!v`'!zDdrg!sp$!#G3`6!#o2$00K!smh!#3^a7flat_ok!sla6sok!sk]!wr-!w$&!wre;symex!#fi$!#HQ_!$RB14dsCp!x$a9sym!$WB%1!yabsentry00I!t_k!#N^a3run!x%e!uK$!t_%!$ZZ=N00!#\S@5bv_eq!|,bregs!|,f_reg!#4/echang!$;%[!so-sr_pi!$>A[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#B>_!v2+_log!#sc9x01!#4:n9HREGS_via!#MS;tra!xTc6s!$;Z^!z2,:!$J%$_!$4F:9False_ind!#k/=9is_nonne!#bu<>pow_po!sND:pow!sJ&".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register and frame invariants (set by the prologue) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: SP+32 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: SP+48 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_1.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_1.FRM ds flush sp).
Local Abbreviation FRM_keep := (DeflStored6p_1.FRM_keep ROM mem S p zp ds flush ra sp HH).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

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

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

(* the frame cells in m, from FRM on the DI base *)
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.


Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* the bytes the inlined read_buf moves: n = min(avail_in, len) *)
Definition rb_nP (X : deflate_state) (len : Z) : Z :=
  if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X).

Definition rb_io (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Lemma ss_ss : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof using . intros [] a b. reflexivity. Qed.

(* a 4-byte store of a value equal mod 2^32 *)
Lemma le4_eqm : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof using . intros a b E. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). exact E. Qed.

(* ------------------------------------------------------------------ *)
(* +0x30c (1.4; len <> 0, len in s1): s6 = strm, n = s5 = min(avail_in (lw), len), s3 = next_out; avail_in == 0 ?
   +0xd8 : avail_in -= n, memcpy(next_out, next_in, n) ret +0x348 (s4 = zext n) *)
(* ------------------------------------------------------------------ *)

Definition rb1_pc (X : deflate_state) (len : Z) : word :=
  if rb_nP X len =? 0 then ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) else ((waddr! AddrP.f_memcpy) : word).

Lemma rb1_blk : forall regs m1 m X len,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> 0 < len < 65536 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_nP X len <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x30c)) : word) m s6p_rom) (mkst R (rb1_pc X len) M s6p_rom)
    /\ DI m1 M (if rb_nP X len =? 0 then X
                else set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - rb_nP X len)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 9 = zw len /\ getr R 22 = zw strm
    /\ getr R 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 21 = zw (rb_nP X len)
    /\ (rb_nP X len <> 0 ->
        getr R 20 = zw (rb_nP X len) /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
        /\ getr R 11 = zw (INP + cs_next_in (ds_strm X)) /\ getr R 12 = zw (rb_nP X len)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x348)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P9 Hl Hai Hni Hnl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (wf_ao _ HWF) as Wao. rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  unfold rb1_pc, rb_nP in *.
  Local Ltac rb1_run dirs len X :=
    run 20%nat dirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] [(9, EVar 34%nat)]
      [(34%nat, 65536); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32); (37%nat, 2 ^ 63 + 1); (38%nat, 2 ^ 63)]
      [len; strm; cs_avail_in (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); INP + cs_next_in (ds_strm X)] X.
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) len) as [T1|T1].
  - replace (if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X)) with (cs_avail_in (ds_strm X)) in *
      by (destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [T2|T2].
    + rb1_run [true; true] len X.
      ex2. split; [exact Hms|]. split; [the_DI|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
      split; [intros Hc; exfalso; lia | fr_weak Hfr].
    + rb1_run [true; false] len X.
      rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                      (cset_avail_in (ds_strm X) v) 8 4%nat v HDI
                      (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) v Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                      ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa
      end.
      ex2. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDIa | f_equal; f_equal; lia]|].
      split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
      split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
  - replace (if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X)) with len in *
      by (destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    rewrite (proj2 (Z.eqb_neq len 0)) by lia.
    (* avail_in is loaded with lw: its unsigned 64-bit view is >= len and nonzero *)
    pose proof (DeflSlow6_2p.sx32_u64_ge (cs_avail_in (ds_strm X)) len ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx1.
    pose proof (DeflSlow6_2p.sx32_u64_nz (cs_avail_in (ds_strm X)) ltac:(lia)) as Hsx2.
    rb1_run [false; false] len X.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      try (rewrite (le4_eqm v (cs_avail_in (ds_strm X) - len)) in Hms
             by (rewrite ?szwrap_mod; rewrite ?Zminus_mod_idemp_l; rewrite <- ?Zminus_mod; try reflexivity;
                 apply szwrap_eqm'; lia))
    end.
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                  (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - len)) 8 4%nat (cs_avail_in (ds_strm X) - len) HDI
                  (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) (cs_avail_in (ds_strm X) - len) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa.
    ex2. split; [exact Hms|]. split; [exact HDIa|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
    split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x348 (memcpy returned; 1.4: strm in s6): wrap (state->wrap) == 2 ? the crc32 branch +0xa4 :
   wrap == 1 ? adler32(strm->adler, next_out, n) ret +0x370 : +0xb8 (wrap 0) *)
(* ------------------------------------------------------------------ *)

Definition rbb_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrP.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! (AddrP.f_deflate_stored + 0xa4)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word).

(*         (E14c-P): and wrap 2: `beq wrap, 2` taken, to the crc32 branch at +0xa4 (a stop of dsCp) *)
Lemma rb2_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 19 = zw buf -> getr regs 21 = zw n ->
  0 <= ds_wrap X <= 2 -> 0 <= buf < 2 ^ 63 -> 0 < n < 65536 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x348)) : word) m s6p_rom) (mkst R (rbb_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw buf /\ getr R 21 = zw n
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x370)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_2b ()) [] "#1Q|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1CQ1Cg005mS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg0077S1Eg008SS1Ff4f3f2O<g009lS1G!s]%2spf6O3g00;>S1H!tj%;XS1If7g00<ZS1JQ!ut$==S1K!ub$1Q!v2%L!u+%Mg00=[S1Ng00>7S1OQ15Q1MO2dO3O2g00>ZS1Pg00?_S1Qp,1p!s^%RO3Q!t@$Q1If8Q!t6$Q1K!t-$1Q17!sL%SO1S1TQ1NQ!t#&T!t#&Q1Pf4O1!sk/9!sk12!tv&U!sp%V!sk-V!sk3g00@fS1Wg00AAS1Xg00A]S1Yg00B;S1Zf7O1O2Q1XQ!s2%Q!v&&!xf&[O2O2Q1W!sG$Yf7!un$CTS1\!ve$D0S1]Q1[!uU-!s%+!sh&^O1S1_!s2%`O1S1aO2S1b!s~+\!s~&Q1\f7!tL'!s%>;!sq%cO1!s$1S1dO1S1e!u#0g00DMS1fg00EgS1gf:!sQ%h!t>$Q1hQ!u5,!{5$iO2S1jO2O2f8Q!zMHQ1EQ1Ff=f<f;O<Q!w0$G@S1kg00HBS1l!uJ11!s+1!s%2!sM/!v^&mO1S1nO1S1o!ue1p!ux5q!t:7!s/%pO1S1r!sW3s!tk:!sO4tg00IJ!uy=O6S1u!vF1g00JTS1vg00K1S1w!sV$!yw&7O1S1xO2S1yf=f<O;!vV%LQS1z!w:M>f=g00M[S1{f<O1g00O6S1|!s2&POS1}f<O1Q1gf<O1O?!y,$H!#3t$QhS1~!sD%~!th&O3!sG/SCS20!sG$20!sG-HQ1CQ1w!s`%!uJ'O3O2O2!|&$TaS21Q1>!s%$Wg00U;S22Q1lg00V?S23p,2fxfA!~0$<!wv=!s+/`O1S24!wS+25!wd226Q1NO3S27f?g00WAS28O5Q!t:'0g00XMS29f>O1f?Q28O5!ub&!#6',0O3S2:!ux'=Q1If0!#3}&M!t-&;O2Q1RO3S2<!sO9T!sO&=O2S2>Q1Pf=!vv/!sS1V!sS&?O2S2@Q1P!wl$!wK,Q1Zf>!yG&3!sm41!#5j,UO1!sr&AO2S2BQ1PQ1fQ1gf?!vC&!sb=L!sb+CO2S2DQ1Pf>!sX@n!sX+EO2S2F!u]-!sU73!sU+GO2!xe7!~h'!xF5H!s_&IO3S2J!yz%!#<4$Q16Q15O1S2KQ1Hg00YjS2Lg00ZJS2M!xa$[RS2NQ2KQ2GQ!s/&A!s/'C!s/'Eg00\2S2OQ2KO1S2PO3!s$%S2Q!{6$\RS2!x`$S!uT,2f1O2S2TQ1IfCf1O2O3!td%i201rpB1120!t{%!s$%i211RpB0121O2f0Q1kQ1lQ1qQ1sQ1tQ!#3?2Q1yf?f>!~s$Q!~nOAf@Q1{f?O1Q1|!s,%}!s,%!xw%!~_,Q1~!s?%!~Z6Q20!sB$!~U8?!~U7!tvSBfAQ1{f@!tv%!s,$}!s,%gf@!tv4@!tv>@!tv;@!tv5Q!#4F,Q22Q1l!#3$'EQ27fCQ!#3<0Q29fBO1!s>&!tG%!#3#$!~\/!~D%A!|?1!~+%@!~+4B!~+9!}g/C!}g5!}J%B!s;2F!tF,!|%22KQ!zl+!zc%G!zc/!z^5!zY/!x5NDfCQ1{!uK%|!s,%}!s,%g!t|$!x51C!x5>C!x5;C!x56!s{/D!s{>D!s{;D!s{3!y0>IQ27fG!y06FO1!s>&!y0AE!y07D!y04F!y0EG!y0;F!y07E!y0IK!y0M!w:'F!w:>G!w:;G!w:4!s]/H!s];H!s]1!wo>MQ27fK!wo6JO1!s>&!woAI!wo7H!wo4J!woEK!wo;J!wo7I!woIO!woR20!ty$!vt8K!vt1g00]2!#:0CMfLf=!#IW&^8S2U!sY/fM!sR'fLO8!sK%_DS2VQ1l!sB%fLO4!s>%`OS2WfLO1!s5%agS2X!sM'p!sM,c1S2Y!tY+fM!vY$g00d9S2Z!sz%g00e>S2[!xH&ZfMg00fGS2\!#QD$Q1yO3!#RY$gUS2]!uy$A!sw&0O1g00gnS2^Q1@O1S2_O3O1S2`Q!sP'!w<$1Q!s?%!#=y&21x!wF$!wD-O!#4F%!v22N!v2+M!v2$Q!v,%!s=$fM!u^$Q2WfM!v$$Q!u{%N!sV&!sC%!uv-N!u[+!sf$Q!ul-NQ!ug3Q!u;/P!u;4!u65!|h>RQ27fP!|h6OO1!s>&!|hAN!|h7M!|h4O!|hEP!|h;O!|h7N!|hIT!|hL!xM2P!xM+O!xM/Q!xM$P!xM+P!xM/Q!sV$P!xM5Q!x<+Q!xM3Q!xMAS!xMG!tl+R!tl$Q!tl+Q!tl/R!tl$Q!tl5R!t[+R!tl3R!tlAT!tlD!z9>VQ27fT!z96SO1!s>&!z9AR!z97Q!z94S!z9ET!z9;S!z97R!z9IX!z9M!x'$T!x'$S!x'+T!x'/U!x'$T!x'5U!wr+U!x'3U!x'AW!x'E!tW%U!tW/V!tW$U!tW5V!tF+V!tW3V!tWAX!tWB!yZ>ZQ27fX!yZ6WO1!s>&!yZAV!yZ7U!yZ4W!yZEX!yZ;W!yZ7V!yZI\!yZMW!ts%!wn'Y!wn$X!wn5Y!w]+Y!wn3Y!wnA[!wnC!tK+Z!tK$Y!tK5Z!t:+Z!tK3Z!tKA\!tK@!y9>^Q27f\!y96[O1!s>&!y9AZ!y97Y!y94[!y9E\!y9;[!y97Z!y9I`!y9M!wb$!w'$f[!wb5]!wQ+]!wb3]!wbA_!wbA!t62^!s}+^!t63^!t6A`!t6>!xp>bQ27f`!xp6_O1!s>&!xpA^!xp7]!xp4_!xpE`!xp;_!xp7^!xpId!xpM!wM-`!w<+a!wM3a!wMAc!wM?!sh%b!sy3b!syAd!sy<!xF>fQ27fd!xF6cO1!s>&!xFAb!xF7a!xF4c!xFEd!xF;c!xF7b!xFIh!xFMZfd!w83e!w8Ag!w8=!sf%f!sfAh!sf:!wv>jQ27fh!wv6gO1!s>&!wvAf!wv7e!wv4g!wvEh!wv;g!wv7f!wvIl!wvOh!v}Ak!v}:fV!#`TOkfjQ1{fiO1Q1|!s,%}!s,%gfi!#`T%g00hPS2aQ1lfkg00iTS2b!ti'!ve%g00j]S2cg00k<S2d!s8$k[S2e!w9${fjO1O2g00lnS2f!s:/O7!x9$!t'+nAS2g!t''[Q2c!s%$!|M$S2hQ!sw&|!sc%Q!sr&|!sr9oHS2i!sr-!se+}!se1}!se-g010OS2j!sj$Q!$$g&!v[&1SQ1g!sS$6!sQ%1[S2k!sQ$!sH$!sD'!#Wj$12eS2!sA33!sA%48S2m!wmM!tZ$!sg%<g015FS2n!sK$!vf&!uy&!uA&!sQ'5!yt/!}->oQ27fm!}-6lO1!s>&!}-Ak!}-7j!}-4l!}-Em!}-;l!}-7k!}-Iq!}-M!yR$mQ!{F3!zC'!yW'{!t^$!yW+!s5&!z>/nQ!{,0!zx-m!zx1m!s`6!zs:!s`0}!s`0!zn$n!zn9m!zn&Q!zi%n!zN+m!zi&Q2!s<3!x\%!z_Nofn!sb'<Q!zZ-m!zZ%!s,$!u$$!sL'!zZ1!us+o!vU<n!vU1n!vU3o!vU<!s`0}!s`0!vU$o!vU9n!vU1o!v?+n!vU-!s<1!vUTpfo!sb'!vU0n!vU%!s,$!u$$!sL'5!~/HsQ27fq!~/6pO1!s>&!~/Ao!~/7n!~/4p!~/Eq!~/;p!~/7o!~/Iu!~/Rq!yl<p!yl1p!yl3r!yl<q!yl1q!yl3r!yl9q!yl1r!yV+q!yl-!s<1!ylTsfr!sb'!yl0q!yl%!s,$!u$$!sL'5!}A7s!uq<r!uq1r!uq3s!uq9r!uq1s!u[+r!uq-!s<1!uqTtfs!sb'!uq0r!uq%!s,$!u$$!sL'5!|]FwQ27fu!|]6tO1!s>&!|]As!|]7r!|]4t!|]Eu!|];t!|]7s!|]Iy!|]Ru!y0<t!y01t!y03v!y09u!y01v!xr+u!y0-!s<1!y0Twfv!sb'!y00u!y0%!s,$}!s,%!sL%5!{y0!u5$w!u59v!u51w!tw+v!u5-!s<1!u5Txfw!sb'!u50v!u5%!s,$}!s,%!sL%5!{=D{Q27fy!{=6xO1!s>&!{=Aw!{=7v!{=4x!{=Ey!{=;x!{=7w!{=I}!{=M!xL$y!xL9x!xL1z!x6+y!xL-!s<1!xLT{fz!sb'!xL0y!xL%!s,$}!s,%!sL%5!zY-!te${!tO+z!te-!s<1!teT|f{!sb'!te0z!te%!s,$}!s,%!sL%5!z1Ap+01@Q27f}!z46|O1!s>&!z4A{!z47z!z44|!z4E}!z4;|!z47{!z4Hp+01B!z7M!x&$}!wl+|!x&-~!s<+}!x&V!w1$f~!se'!x,0}!x,%!s,$}!s,%!sL%5!yj+l!sf$!tP+~!tPZA!x`%!sh&!tS0~!tS%!s,$}!s,%!sL%5!yXCDQ27!w,$!y[5!tB$O1!sD,!ya@!tk$!yd7~!yd3!s~&!ygB!tE$!yj:!sh&!ym4!tR,!ypGF!ypM!x0$B!x0'!tM0!x3RDp+01C!uV-!x6/!s:&Q1|!s0+}!s0+!sX+5!ym&!tGQE!tL$!sm&C!tG6C!tG+C!tG+C!tG+CO1O5!yaAH!ya&F!ya9E!ya%F!yaID!ya6!tV'!yd4E!ydHF!yd>E!yd:D!ydLJ!ydM!x#QG!vT%!u:%E!x#$1Wg016QS2o!sG$O1Q1W!sz&!s6+Q2Yg017aS2p!t1@!v;-8p+01H!si%!wf%!v|$Gg018lS2q!s\'O2S2rQ1EO!#dw2p+01I!#y1A!z20G!z2+G!z2+G!z2+G!z2EL!z2&J!z29I!z2%J!z2IH!z2:G!z27I!z2HJ!z2>I!z2:H!z2LN!z2I!sF%f0Q!yF%I!yF2J!yF'Q!yAII!yA'K!sd%!yA-JQ!y/=L!#zVB!t`,K!t`RJ!t`'L!sd%!t`-K!t`>M!#{$?!zg0K!zg+K!zg+K!zg+K!zgEP!zg&N!zg9M!zg%N!zgIL!zg:K!zg7M!zgHN!zg>M!zg:L!zgLR!zgQ!xx,M!xxRM!xx'O!uK%!xx-N!xx>P!#|SB!tNKN!tN'!v?$O!tN/O!tN>Q!#}$=!zF0O!zF+O!zF+O!zF+O!zFET!zF&R!zF9Q!zF%R!zFIP!zF:O!zF7Q!zFHR!zF>Q!zF:P!zFLV!#6/R!xfKP!xf'R!tw%!xf-R!xf>T!#~VAp+01S!sf>U!#~V;!yL0S!yL+S!yL+S!yL+S!yLEX!yL&V!yL9U!yL%V!yLIT!yL:S!yL7U!yLHV!yL>U!yL:T!yLLZ!yLS!u0%!w~>X!w~IV!w~+V!w~+V!w~+VO1O5g019Ig019dS2s!t%$O1g01;>S2t!s5&f>O3Q!sC/<T!s5&YO1Q!sM%YO1f?O3!s4-!tZ3Y!tZ+Y!tZ+Y!tZ+Y!yZ$!x&+!#x$&p+01ZO1O2Q1vQ1[!$]C,2S2u!x\/!#m[&!sX-!$]o7!#dK%!sM,!$YM/WQ1Hg01<oS2vg01>>S2w!tp&ZO!w9$!s5$!sW&1S2x!t'-g01?XS2yg01@5S2zg01@US2{!sA%A5S2|!sr/O2O1S2}g01BQS2~!sA/S30O2Q2yQ2zQ!sf$Q!sa%!tF'O2S3!sM$2Q!s_%!s?/3!ta&XQ1YQ!so$1XQ32Q2}!z3/!}fA_!}f&]!}f9\!}f%]!}fI[!}f:Z!}f7\!}fH]!}f>\!}f:[!}fLa!#NIK!zl5\!yk%!zZ<]!zZI]!zZ9Q2vQ!zP+!u{$Q!zA0!yJ6!vL+2O1S34Q!z$+!s<$S35O2Q!yJ25!yJ+34!yJ0!uH8^!uHI^!uHF^!uHK^!uH,6!uH,!s<$S37!uH57!uH,6!{jKc!{j&a!{j9`!{j%a!{jI_!{j:^!{j7`!{jHa!{j>`!{j:_!{jLe!{jY|!tL'!y$Fa!y$Fa!y$Ka!y$,8!y$,!s<$S39!y$59!y$,8!{H>!tw$b!twFb!twKb!tw,:!tw,!s<$S3;!tw5;!tw,:!zwIg!zw&e!zw9d!zw%e!zwIc!zw:b!zw7d!zwHe!zw>d!zw:c!zwLi!zwY}!tL'!xWCe!xWKe!xW,<!xW,!s<$S3=!xW5=!xW,<!zN2!tN/f!tNKf!tN,>!tN,!s<$S3?!tN5?!tN,>!y}Gk!y}&i!y}9h!y}%i!y}Ig!y}:f!y}7h!y}Hi!y}>h!y}:g!y}Lm!y}O!x-/h!x-Ki!x-,@!x-,!s<$S3A!x-5A!x-,@O!#4|2!t/7j!t/,B!t/,!s<$S3C!t/5C!t/,B!y5Eo!y5&m!y59l!y5%m!y5Ik!y5:j!y57l!y5Hm!y5>l!y5:k!y5K21!#44R!wg7l!wg'!wd,!s9&!wa2!sE+!uK%!#Ih'!sx4!sF&!s&$2!sf6n!sfBn!sf,!xl@23!xl%21!xl820!xl$!sD&!xlDo!xl:n!xl620!xlG21!xl=20!xl:o!xlL5!xlM!wF0!tI$!wF>!u,&!wF$g01CoS3DQ1!#KG/2!wc%1C!$8,$p+024!$Lp;f0!$Lc'!w{$!t&$7i231z!tr$3ftQ2ufEO6!st,3!$Mf=u!su0!y}%7Q!tr0|!t7+!tr05!$C[1!th,!sW$4!sq%!tc&q!#E2+fB!tj/4!$DI2!sN+!st03!tg7}!t6+!tg06!$;e1!tg,!sW$5!tg0n!#>z+f?!tg/5!$<S30!tg2!tM,O7g01DK!#x2B5flushp,2ra!#x?-,2HHO!|S%!~<%E!sD$!yj$!sN&bO2S3EO2S3F!sN-Yp,1SO2S3GQ1XQ2y!$60$!%Hk4!s+/LO1S3HO1S3I!|^&!s$+S3JO2S3K!t=&LO2S3M!t='\!{[$!y]&O2S3N!tB%!yq,2uO2S3O!sd$O2S3P!tx/!xT+!|8%2y!xe,!s^%Q!s^+R!s^1i!s^3!w\+v!w_$!#D$'!sc$S!sm+T!sm1\!u0,U!sp'!$`n,2S3V!un&WO2S3X!sd0!%^^'2S3Y!sd&!s:'!w74^!vl'!#[^%[O2S3\!t'&]O2S3^!t'/g01E_S3_!y?$!u^-!s8+Q33O2!uM+`!s_/FfS3a!s_-\!s_$!s8'!|5&2x!#90$!sg&!tU$cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3i!#9_$3FQ3i!#9&@;!#9&%9!#9&88!#9&$9!#9&G27!#9&826!#9&68!#9&G9!#9&=8!#9&8!tU&!#9&F=!#9&K!vi%1WQ3MQ3h!vrA?!vr&=!vr9<!vr%=!vrI;!vr::!vr7<!vrH=!vr><!vr:;!vrLA!vrM!vi$1WQ3PQ3g!vrAC!vr&A!vr9@!vr%A!vrI?!vr:>!vr7@!vrHA!vr>@!vr:?!vrLE!vrM!vi$1WQ3RQ3f!vrAG!vr&E!vr9D!vr%E!vrIC!vr:B!vr7D!vrHE!vr>D!vr:C!vrLI!vrM!vi$1WQ3TQ3e!vrAK!vr&I!vr9H!vr%I!vrIG!vr:F!vr7H!vrHI!vr>H!vr:G!vrLM!vrM!vi$1WQ3XQ3d!vrAO!vr&M!vr9L!vr%M!vrIK!vr:J!vr7L!vrHM!vr>L!vr:K!vrLQ!vrM!vi$1WQ3^Q3c!vrAS!vr&Q!vr9P!vr%Q!vrIO!vr:N!vr7P!vrHQ!vr>P!vr:O!vrLU!vrM!vi$1WQ3`Q3b!vrAW!vr&U!vr9T!vr%U!vrIS!vr:R!vr7T!vrHU!vr>T!vr:S!vrLY!vrM`Q3bg01GlS3jg01I=S3k!#Ns%Wp,1SQ3Jg01JIS3lfnp+01bQ1Ng01K[S3mp-0Q1CQ2Og01L7S3nO1g01LcS3oQ!s3&MCS3pQ1Cf1O2S3qg01MaS3rQ1C!sE$N?S3sg01NcS3t!s;'ONS3ug01OmS3vQ3vg01PMS3wg01PmS3xQ!sQ&Q3uQ!sG$Q!sB$QQS3y!sB:R5S3z!$#o$R`S3{!wv$YO2S3|g01SCS3}g01SjS3~!sA$3O2S40O4g01TMS41O7S42g01TmS43!t27f3O6S44O7S45Q2^Q3vO1Q42O8g01UQ!sX,wO2S46g01V3f0f2g01VeS47Q2Lg01W?S48O2S49Q1H!s9&_f0f2O2Q48O3dg01XK!u2%f1O3O4S4:i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xs$7i284__p!s4%8S4;!xA&1!#M-%f0O2S4<!x+$4=!s:&!s3$>!yt-7!s+$8S4?f0Q3Lp,1SfKO3i297__arith!tJ$9i2:;liafast_de!tn%:Q1NQ!ya-!yO$Q!yW&Q3qQ!yC&Q3s!w>7Q!x}9Q44Q!x{9Q!xv'XjS4@Q1CQ40Q!y#%3JO2O3S4AQ!x|$YMS4B!s>$!yE%[O2S4CQ10Q!#yV$S4DO4Q!y2%EO7S4F!xg+!tI?Q!t-$Q!t%%4CQ1<O3S4G!sq&O8Q46Q4:!x<%!x0%!x#%!ww%!wo%!wl+f1!#R@$f0!u4$!#Rw$4HO2S4I!s@&1!s@&j!#3:&!wy/f0Q3G!wv'!wk%!w\%O:!$RD$Z0S4JQ1XQ3Kg01ZJS4KQ3kO1O2Q!s>$g01[PS4L!s;$!#Y9$!sT$J!|m%4MO2!sQ'!si%\VS4N!si0Q2yQ!s9&!#UV,oO1S4OO1O1S4PO2S4Q!t+&!sy%O2Q3jQ!#4Z'X!#W#-Q3lfop+01_!yr%Q4;Q!zY%W!sM+f<!uf1g01]_!#\I%3HWFO!#gE'!#`s%!%gL+!&2N$!&-C+!&2U'9!#Y/$O2!{90!{<5g01_0S4R!yr$pQ1Cf2O2f!s=$NS4S!yN$O4!{_[!#4M84O6S4T!zWB!{u&g01_l!tk$!#5c$!&7j%2S4U!{r'xO2S4VO3O3S4W!{5$!{r'O7!{lJ!s]%!{^Ki2;4__x!#:Z$;!{l1!{o$2!{o+1vf1!tp$!#ZG'!{p+1vf2!sA+!{w7;!{},U!xR-!yL+=O4!yL/i2<1H!s1$<!|?$!{O'VQ!|52Q!|0&!#^z,!ys$y!|5&X!|5/VQ!|034Q!s_/!sT%O2g01`OS4Y!tG-K!|P'1!#c?3!s82S!#?h%!s$6S4Z!tH+!}G,!&9_4!s;/!su@[!}q0!tz-q!~b/1qQ!~H%\!~H2S4]f!#l`$a^S4^Q4]O1Q!um0VQ!u%-4[!vK5!sO,!tB-4\!vt7S4_f!s6$^Q4_!}c$bo!#h[d!#h0$!sN%!xj$!s3'!w$$!#io$2p+02H!%F1Np+02]p+02\!#n2%[O!$DT%!s0%}!s0+g!s0&!&#q$!#k_']!%=tD!t,$!v@$!#oC-!s8$!%2{,!ss&!%3`8!si4|!si>!%&l8!si4}!si3j!si+!${@6!sT'!${C+!sR$!sI$!sE-!$t^%!sB8!#JE$!$gcO2^!t`&!sk+!$ld12\!ww+\!ww+\!ww+\O!%F7Kp+02a!#Ld%_!#Ld8^!#Ld$_!#LdH]!#Ld9\!#Ld6^!#LdG_!~q&!#Ld6^!#Ld9]!#LdKc!#LdK!z,+_!{eI^!{e4^!zz6`!{e?_!{e4_!si9!{e=_!{e4_!{e6`!{e<_!{e4`!{I/_!{e1!sB4!{eWa!t`&!sk+!{e3_!{e+_!{e+_!{e+_O!%GB:!t'$!w6?`!w64`!w66a!w6?`!w64`!w66a!w6<`!w64a!vr/`!w61!sB4!w6Wb!t`&!sk+!w63`!w6+`!w6+`!w6+`O!%G{Ip+02e!#3s%c!#3s8b!#3s$c!#3sHa!#3s9`!#3s6b!#3sGc!#3s=b!#3s9a!#3sKg!#3sTc!zn?b!zn4b!zn6d!zn?c!zn4c!zn6d!zn<c!zn4d!zR/c!zn1!sB4!znWe!t`&!sk+!zn3c!zn+c!zn+c!zn+cO!%H}8!t%$!vI?d!vI4d!vI6e!vI<d!vI4e!v,/d!vI1!sB4!vIWf!t`&!sk+!vI3d!vI+d!vI+d!vI+dO!%IUGp+02i!~7&g!~79f!~7%g!~7Ie!~7:d!~77f!~7Hg!~7>f!~7:e!~7Lk!~7Ug!z%?f!z%4f!z%6h!z%<g!z%4h!ye/g!z%1!sB4!z%Wi!t`&!sk+!z%3g!z%+g!z%+g!z%+gO!%JN6!t#$!u\<h!u\4i!u@/h!u\1!sB4!u\Wj!t`&!sk+!u\3h!u\+h!u\+h!u\+hO!%JuEp+02m!|]&k!|]9j!|]%k!|]Ii!|]:h!|]7j!|]Hk!|]>j!|]:i!|]Lo!|]M!y<'k!y<<j!y<4l!xx/k!y<1!sB4!y<Wm!sp$!sk-!y<3k!y<+k!y<+k!y<+kO!%Ke4!s}%!tj-l!u-1!sB4!u-Wn!sp$!sk-!u-3l!u-+l!u-+l!u-+lO!%L-F31!{B&o!{B9n!{B%o!{BIm!{B:l!{B7n!{BHo!{B>n!{B:m!{BK33!{BM!xf'o!xJ/n!xf030!sB/o!xfY31!sp$!sk-!xf3o!xf+o!xf+o!xf+oO!%Lg231!te-30!teZ2!yD%!sk,!te230!te'!s0%}!s0+!sX+!%LyB35!zK%33!zK832!zK$!sD&!zKC31!zK930!zK632!zKG33!zK=32!zK9!tU&!zKG7!zKM!xE$3!xE/2!xEZ5p+034!uV-!xE33!xE+3!xE+3!xE+3O!%L|Y36!tL$!sm&4!tG64!tG+4!tG+4!tG+4!%0AC39!yd&7!yd96!yd%7!ydI5!yd:4!yd76!ydH7!yd>6!yd:5!ydL;!ydM!x#Q8!vT%!u:%6!%L|%!%FW$38O!%FW/!s6&!%7kK!v1$!t-$!wh$8!w\&!vr$8!%2'<3:!%L`M!tb%|!s0+}!s0+g!s0&!ynC=!yn&;!yn9:!yn%;!ynI9!yn:8!yn7:!ynH;!yn>:!yn:9!ynL?!ynI!sF%f!%L`%!u0%!y/-;!y/R:!y/'<!sd%!y/-;!y/>=!%L`K3<!t`R;!t`'=!sd%!t`-<!t`>>!%L`K!t`%|!s0+}!s0+g!s0&!zgCA!zg&?!zg9>!zg%?!zgI=!zg:<!zg7>!zgH?!zg>>!zg:=!zgLC!zgQ!xx,>!xxR>!xx'@!uK%!xx-?!xx>A!%L`i!ve$!tN$!s}$@!tN/@!tN>B!%L`I3@!zF+@!zF+@!zF+@!zFEE!zF&C!zF9B!zF%C!zFIA!zF:@!zF7B!zFHC!zF>B!zF:A!zFLG!#6/R!xfKA!xf'C!tw%!xf-C!xf>E!%L`D3D!sf>F!%G`G3D!yL+D!yL+D!yL+D!yLEI!yL&G!yL9F!yL%G!yLIE!yL:D!yL7F!yLHG!yL>F!yL:E!yLLK!yLS!u0%!w~>I!w~I!%g7'3!%g7'3!%g7'!uk$5g01d@S4`!#DeB!$/z=Q2h!$;i$g01ePS4ag01f;S4bQ2h!&LT&!s%/hO1S4cO1S4dO1S4eO1S4fO1S4gO1S4!'HP&!$<s$8O1S4iO2S4jg01fSS4kg01g8S4lQ1CQ4bQ2zQ1\g01gWS4m!tY$[Q47!xo$[O2Q4hQ4i!s7&!so%nO<!$Eo3!$==%!$=;+!$;2?Cg01h9S4o!$<-%!s~%p!$;B%!$;@:Q4jf0!$9e$O4i2=7!$Gb%!s9$=O>Q2Z!wE%g01h`S4q!u:$Cg01i=S4rg01iYS4s!s<%O2S4tQ2hg01j9Q1E!wy%2sp!w~1O6S4ug01kGS4v!s`%Q1YQ1YO4S4wO4S4xO3g01kgS4y!sF&4xO3!z3%1WQ1X!$&r'g01lDS4zQ1<!$Jf${!wp%4{Q3OO2O2S4|f4f1f2f1!sG%}O2i2>2Hx!{H$>!s+$2Q1=Q4|!{40!%iB1!sQ$!{4$!zUa4c!$D_&aQ4bQ4cQ!ys+!'QK$3O1O1S4~!x/%50Q4kQ!yn1Q4m!s^$~!yX'~!yi,!y^d!yS&~O2S51Q4oQ!yYE50!yY,!yN4Q!yI'Q4rQ4t!u/$uQ!xU$52O3Q!xP+52!xP2!#{O&!xA/Q!xA$53f6f1Q4}!#4U%!x3-53!x30N!x3zd!x31d!x3,x!w~&4!w~:d!sI$!~i%x!w~n4V!wsJ4!wsOd!ws,5!ws05!ws2i!ws6S!ws%6f8!ws;6!ws0P!wszf!ws1f!}$0mO1S57!w{&8!w{:fQ57!w{&57!|{t!sy%!x'H8!x'Of!x',9!x'09!x'1!%%P'!x'/\!x'%:f:!x';:!x'0R!x':g01lnQ1E!x&/!#8`3p,2HLO8!%-4%!%&:,g01n>!sdLXQ1[!%,W,g01oO!scR!%-t'g020`!scK3N!z~$!'WH-p+03W!#C%-!#BT$X!'Sq%4i!'S3$5;O2Q1Pp,!%j90!sU31[!sU&<!sU$Q!&'/'!%-J1!$fr&1O1S5=O2S5>O1S5?!t$>KQ3HO1S5@!t0&A!t0&!%3d5!$NN,!%3T55BO2O1S5C!t;@1oO1S5D!t;&E!t;%1!'ef4!s%-!'\;+!t:,F!s,%GO1S5H!t?A1Q!%AJ$S5I!tD&J!tD,2Q!sq'KO1S5LO3!sn<!uq%m!sT%MO1S5N!sv&OO2Q5C!'Sf&!#nBBZ!#K=%X!#K=8W!#K=$X!#K=HV!#K=9U!#K=6W!#K=G!'/^:!sh&O!#K=6V!#K=K!'/gL!wN/ZQ!|7B[Q!|%$!{P7[Q!{:$!zV7[Q!z@$!yX7[Q!y=$!y$4[Q!x]5!sa2\!tZ=\!tZ=\!tZ=\!tZ:\!tZ3!z7A^!z7&\!z79[!z7%\!z7IZ!z7:Y!z77[!z7H\!z7>[!z7:Z!z7L`!z7X^!x:=_!x:=_!x:=_!x::_!x:4!s_2`!t==`!t==`!t=:`!t=1!yOAb!yO&`!yO9_!yO%`!yOI^!yO:]!yO7_!yOH`!yO>_!yO:^!yOLd!yOXb!wu=c!wu=c!wu:c!wu2!s]2d!sx=d!sx:d!sx/!xmAf!xm&d!xm9c!xm%d!xmIb!xm:a!xm7c!xmHd!xm>c!xm:b!xmLh!xmXf!wX=g!wX:g!wX0!s[2h!s[:h!s[,!x3Aj!x3&h!x39g!x3%h!x3If!x3:e!x37g!x3Hh!x3>g!x3:f!x3Ll!x3Xj!w;:k!w;,g0220!ti$!%Q,$LQ1Cg023NS5P!$kE+YO2Q1Y!u|'n010!s#$20000S5Q!#N4$5QQ!+-?$g023k!sz2Q!su/xO2!sr'Q1Y!su3R!su&R!su,5H!$8j$3l!$A-:3k!$<6$bO7g026RS5S!sY+!%R[13ZO1S5TO2S5UQ4hp,1SO5g027U!sX&m!t3<!%gx$2cO7Q!t-+m!t-04PO2S5VQ4h!y1,!%e#$5g028_p+03n!#UX'+03mp+03MO5!sw,n!#L&,4OO1S5WO2S5XQ4d!zP&m!su&9mS5Y!s:&!$>'-2g02:OS5Z!{-0!$>M05P!s_7O2!s?,o!s?/Q2LQ!sv14!%d40!}s?46!}s%44!}s4LQ1=f!'}>4!+1$:1!x+$!s$9S5!#Ps&\!s~%!uA+4!z#$[O2S5]!t9:!%\g42!%-A$!t,-^!s51_!t<&`!+#L6!tz$!sX3a!sX&b!{Y1!s401!vF,!#4uB42!#4u841!#4u5!uz%!#4uB44!tx%c!#4x843!#4x8!tX&!#4xE48!#4xI1!u301!u3/S5dg02;2S5eg02;SS5fg02<\S5g!|Q%43g02=cS5hp+045g02>hS5iQ1CQ2NQ1C!|l$!s0$Q5>!s/&!}x+!sH%+04!s1-0!sK'Z!uc&!s6'!vU'2!vU%jQ2OQ1CO1!+'^&!s$%g02?ES5k!s0$@MS5l!#sQ$!sp$1}!s0&g02A[S5m!s5,C<S5n!t,'4g02D]S5oO4S5pO3S5qg02EbS5rg02FkS5s!#rv6!s%^4hO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?Q5TQ4hQ5sQ!sA%@O4S6AQ2NQ5fQ5rQ6@Q5WQ4dQ!uy/!sb%BO1S6CO1S6DO1S6EO4S6F!s`%g02H4S6GQ2Rg02I=S6HQ6Eg02IoS6IQ1[O1S6JO4S6K!t9&!sR'K8S6LQ6EQ6I!zT+1S6MO4S6N!te-?Q4P!u/&2cQ!tP%OO1S6PO4S6QQ2OQ5f!{8$6RO3S6SO3S6TO3S6Ug02KjS6V!{7'Q!#:J'p,1Sf6g02M5S6W!{4'1C!|>%!sD$0O3!|V$3S6X!#gb%!%>6A!#k`?0g02MSS6YQ40!#f`A!tE$7S6Z!t_+f0!t]%1!s>$[f0!#XP$!#g+$!s+$:S6\g02N:S6!'[-$!%8<%vQ4iQ2z!zE$O2O2S6^O2S6_g02NZS6`!sR$6^!uWI!%8-P2Q4E!%6c-!sM<!vWBQ4o!%6}+S6aO7S6b!%7,BS6c!v\$WQ4<Q4H!#Gr$4>Q1\f1Q!+Fl$S6d!#6?,7S6e!vv%p+01hO2!v{/O3O6O8Q2!v5$1@O1S6fQ6f!#7j&?Q6fO1S6gg02O=S6h!z/&4!#dr$g02P>S6iQ!#6I$6Q!#6DS2!#6O3!#:-,!#6D1!|V&!#6D9Q5kO3Q!#6:'!$MC'!s0$!#65$!s0$n!sq'4Q5oO4S6kQ6?O2S6lQ5TO2O1Q4hO4g02QCS6mQ6ff0O2S6n!#GK%Cg02QeS6of0O1Q6iQ6kQ6@O2S6pO3O2i2?2bs!wp$?O2eQ!#9j+Q5pQ6AO4eQ5e!~`$qQ6FQ6TQ!}|/!#CL+!#8K$!s0'f4Q!~'$!sB/C!#=V2!~7,!{[&6ZQ6[f0!sH&4O1!|g1Q6]!sv/!|e2d!|e'qO2Q6`!sP-6q!|cy!|<C3}Q4C!|<+r!}8l!%I}'0Q1:!ym$!%A~&!}BEs!}B,1Xf0!#Du$6t!}L2!%Ev':!vs%!#A:&!}V'u!wk/!#J2$!}\:!}T/6gQ!}G3Q6pQ5W!{+%dO4Q!zu,Q!zp1EO2O3!#B-%!zg7F!zg1KQ6S!xc-NQ3ng02RbS6vg02SNS6w!|%%T7S6x!sJ$!'Xu%2S6yg02T`S6!%O\$2UI!s-&j!#J[%S6{Q!s[&d!te$3g02VHS6|O2!yw'O3!yyO!xcB6Y!%Gk&!#L-&S6}!#:Y&!yj&g02W4S6~!t/[!zh+!x$$!y\@!~%+f0!#FD,7!&6W%f1Q1[O3S7!ta$XS7!yR&S7!#GL-7!yX/f2!yU1!#zh&CQ6i!xL$EO2S74!s4'J!w;$1!xr4K!xr1NQ6R!&8<'!sd,MO2O3!sb4N!sb1!#@['!#5D/VQ4hQ5jQ5jf5!#56%5j!v++Q6j!#5$;5c!#4y45jQ6^!#4Z$!s1$!#4S^6b!#3b'!#=$D!~a-\f0Q1jO2S75O2Q!#<u0!u,$p+03i!~;\lQ4P!#:A'!~;=P!~;BQO4eg02X5S76!wh%O2O6!s$'g02XVS77!sY/!#F_%AQ6UO3O4S78eQ78g02Y^S79!sj$!t1'4Q6kO3!sX'Q!s/'!#Fw&!#GT+F!s|,!#Fh'O3S7:O3S7;!s2%<f0O4Q!tZ+4Q6kQ7<O4S7=eQ7=g02ZmS7>!#PT%!#PQ$7Q5;O2S7?Q!#vN;47Q5<O2S7@Q5?O3S7A!sG6AO2S7BQ5CO3S7C!sG6!|T$DQ5HO3S7E!sG6JO2S7FQ5LO3S7G!sG6OO2S7H!t1&I!sG52!u?$J!+ZE$7K!sG6=O2S7L!#T,-S7M!sN6?O2S7N!#T=-S7OQ3mO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2fLQ7>Q7AQ7VfH!s1$CQ7UfD!s1$EQ7Tf@!s1$GQ7Sf<!s1$IQ7Rf;!s1$KQ7Qp+03o!s4$MQ7P!#]]$7>Q!tQ$!#^d$1NO4!s$3!u>,!x;$Q!#E?'7!#E?T3!#EJ3!#6-+!sd'c!#E0G!$j+'!s0$!#E0$4!#E0'4!#E0+7WQ6@O!#Y|17@!u@&7WQ5sQ6=O1S7X!sL4B!sL+g02[HQ6@Q6IQ5BO1O2S7YO2O1S7Z!sY0D!t#,6IQ5GO1S7[!t#4F!sL1KO1S7\!sL4HQ!t'2J!s]-?!sU4L!uJ1BO1S7]!sL4N!sL1CO1S7^!sL&3m!#[,-!s$%S7_eQ7_eg02\QS7`Q7W!{4&NQ4s!#?'$]ZS7aO2S7bQ!$GS$7aQ4iQ6@O4Q2NQ!s=/1[Q7X!s=55@Q7Y!s=6DQ7[!s=6IQ7\!s=6N!sk81MQ6?!s=6TQ7]!s=6VQ7^O4Q2OQ7b!zC3!#5f$cO3S7deQ7dQ7>Q1WQ3GQ1\p,!&@w5!s%~!s%Id!#cd-!s$uS7eO1S7fO2S7gO2S7h!z%$!#mm&5>O2S7iQ1\Q5>Q!sM%jO2S7!#n9$WQ3YQ1\!#3/+!sH%lO2S7m!so/!~2%2S7nQ1\!s3$!sQ&oO2S7p!sQ33O2S7q!sQ&3Q1eO2S7rO2S7s!tm0!#4&$5!~,%t!tX$!s8'!$J|$7uO2S7v!s[1!#Rh&5!uw%wO2S7xQ1\Q7w!xn&7!&`+$7yO2S7zO2S7{!#84%|O2S7}O2S7~O2S80O2S81O2Q7>Q3GQ7g!%ko2L!#V0&kO!%km/!%s3a!%qYK0Q!$TZ'!w7$82!#Oa&83!%qYHS84!tu&4I!#NG$!so%5!#Bt-!s+$8S86!%q>'!uj6O4Q7>Q7kQ81!s/$iQ7j!%v3x!$G6E!~G3_!{z-87O2Q3}!#_p-4!%l}J3|Q3}g02^c!wF&!$HM%=O2O3S88!%uuOS89!%zf/87f0O2f1O2!#xE&qf1!t&$S8:!#Rm0!wX';f0Q3E!$D\&1o!zEp!%zRX!#W+&!%pxR88Q4oQ!{$+!vaK<!%y[0f0!%p['\Q8:!{4$!vW7=!&Z4$87!vZ$O2S8>!vd;!{?&mQ80!~g$YQ7l!~g3!%fL,+01W!wM~!wMM!%~t1[O2O3!w`2S8?!wc+!#38L@!%}n7[O!&P?'8AQ!#3G8Bf0Q3Y!vJ?!w3&pQ7~!s/$nQ7o!w32!#9-$6!t;$!s0$!#|q$!{`~!{`N4o!{`8!v{MC!v{0\!{6,!vp9D!{-%!#<G$6!v/=!vv&sQ7}!s/$qQ7r!#7D~!#7D:|!v@$!#6x842!vCKE!#66,\!&1v%f1O2Q!&1f78F!yL+5Q1e!vC%5!$+4$!yL~!yLQ!#:V%eO!#=Y+G!yW/G!v:KH!yW5!,81%\f1!uu%!vA6I!vA$!y^&5!vA=!y^&vQ7|!s/$tQ7u!}V3X!#C-%7!$+a%!s5,!$/:$!w:~!w:-!#is0!wGE51!#9pQJ!w//!#iE$\f!#Ep$!w$7K!}`'!v,,!v9B!w2&{Q3m!s/$xQ7z!#5b3!#Fo+!,A]$8LQ1jO2Q8L!#jB$!w3~!w3/a!w3Q!#F2%yO!#>,RM!w;/75!w;'7y!w;9N!w;+8L!v3;O4!#YO3!#Jp-g02_FS8O!#YM%8!#YMT4Q!#YX2!#L7,!s6%7w!#YMG5!#YM'5!#YM'5!#YM'5!#YM+8PQ6<O2S8!$>W%8QQ7fO!$Im&!#MB&8OQ8PQ6=O2S8!$>1%8R!sO>>O2S8S!sO&S!sO>BO2S8T!sO&T!sO>CO2S8U!sO&UQ!,Ec,!sO2DO2S8V!sO&V!|s$!sO9OO2S8W!sO&W!yy%2!#Y13S8XeQ8Xeg02`KS8YQ8P!#Y$%4lQ1!td$ZQ4v!$l7%6<Q7fO4S8[Q2NQ!s@0=!s@&\!s@4>!s@&]!s@4B!s@&^!s@4CQ1eO4S8_!s@4DQ4~O4S8`!s@4OQ7yO4S8aQ2OQ8ZO1S8b!#Xa18cO2S8deQ8!#Xa$!&Fw+!yq,7!yq+7!yq+7!yq+7O1Q2df0O6S8e!v{&eQ1KQ1cO1S8!xN$S8g!},$!w]%!t2Z!&zP&O6S8!$pq%8h!y-&S8i!t/%S8j!t2_h!t,%k!t,&k!t,+l!t,'m!t,^4c!t,%n!t,&n!t,+o!t,'p!#Vm$8qO2S8rO2!#`5$aUS8s!t5,f0O2Q8gepB0122Q7>Q8jQ8r!sR%bnS8t!tW,!sR%i!sR/mQ8qQ1CQ8t!tt,!sM%l!sM/p!#r]%8t!u9,!sM%o!sM'!#5s+!v42g02dGS8u!#5p%:!#5pT6!s1,5!#5p/7!#5p'8L!#5pG!w^D!#5p'v!{/%3S8w!wh&wQ!{#%!z|98uQ8v!zW-3S8x!s_&x!xI&!s_@h!sZ%y!sZ&y!sZF!yY$3S8z!sZ&z!sZ1!#4{+S8{eQ8{eg02eMS8|!wP&9!wPU5Q!#:M2!wP&6!$3&46O1O1!w\H6!w\+6!w\+6!w\+6!w\-}!#5-22dQ8f!#f~$!s=0!&4f%1e!sB6h!s=84c!s=%!#5m+S8~O2S90eQ90Q7>g02fWS91!#v?%8!wI$vg02g`S92Q2Lg02hgS93Q!$A>$!#\K'5MO1S9!$H~$95O3S96Q2RO4S97O4S98Q1WQ!s}3Q!sx$Q93!$Ai%1KQ94O1S99O3S9:!sf&;O4S9<!xX$Q7>!#43&UO2S9=Q!'#3195O!&I]$!#bTb5!#^BM!#V]25TO2!$23+!#CSH9>!tz&!&Yi&!&L+$!sq$!#CT69!#Ya5Y!#F_o!#X],!#YRN95!#YR'!&X/W8AQ!&Ny&!x;+!uv5!#Y24Y!#FG4!#3O&2yQ6iQ8v!$<f$9@!vt$S9!'D+%2yQ9@!t:,O2eg02inS9BQ8vQ96O2eQ2Lp-0Q4y!zo'7O3g02k4S9C!{80q!sG-S9DO4Q!sl&DO2!$S],101eQ98eQ7>Q!{@$!{>-XO2S9E!tg%p,1SQ99!th&S9F!{<~!{<EW!{<VG!{<9W!{<;H!#m`/m!#m`~!#m`<!{729!{7ZS9I!ut'!&`#+!x<+!ut7J!#mj/m!{8G@O2S9K!vp$S9L!{8,K!t8,O2e!zE':!{37;O3S9MQ!{1;!sE$N!{1,N!{16<e!#AP%g02l9S9O!sq/!#Jj$!st$O2S9PQ97Q2NQ9PQ9;Q2OQ9PO1O3S9QO3S9RO4S9SeQ9Sg02mCS9Tp,2fxQ1lg02nPS9UQ5wQ2NQ2LQ2R!s/-OQ!&x<$O3S9VQ2NQ1?Q7aO1Q6mQ7a!vG&W!s?6EO2S9X!s?6P!$>L$!s<&O1S9Y!#;y%9ZQ7cQ8cQ9Rp+04;Q!#?CM7!s1,!#Cx%!#?C%8!#?C4!,uW$9[!#?F8S9\Q5k!#?G+!%iT'!s0$!#?G$8!#?G'8O1O4S9]Q5oQ2!$d/&9Q28g02oaS9^Q6IQ5[O1S9_Q2NQ7aQ5s!&M-%!s4$6IQ2H!s4+7X!sK,4cO1S9`!s7-dO1S9a!s7-eO1S9b!s7-fO1S9c!s7-gO1S9d!t:'@!s@,5tO1S9e!s@'P!tO']!s/'^!sR-x!to+5sQ5y!s40z!s40{!s40|!s40}!u],]!s=,60!s=,!tB'6?!s8'Y!s/'[!s/'\!sA35sQ67!t7/68!s409!s40:!s40;!#E<$!zH$3!s$GS9f!sC?gQ2Og030kS9hO1Q2cQ6OO1S9iQ!#D`$!#U5'!#T|'!#Tk'!#TZ'!#TI'!#T8'8aQ!#F947y!#F9<!sB8h!s=84c!s=9!t/94e!s=9f!s=9g!s=9!tX95t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!x:962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=%!#\D2!s$cS9jQ2NQ92Q96!s/':Q2OQ9!$Aq$9kO3Q2O!#<6%92O2O1S9l!sH'Q!#`=%!s%$7a!#`C$9mQ4lO2S9nQ7aO2S9oQ4vQ!s4$!s/$mQ4lQ4v!sV%!$gC$O4!$I_%P!uq%!sYB@Q5WO4!$UO%E!sYH?Q5T!t4+@O4!u8$o!#=N&pO3O9S9qQ7<Q47Q4sg0322S9rQ3o!$I#$2S9s!s~$!s9+Q!sU$O4S9tO2Q1HQ9sg033<S9uQ1lQ!#>n$48Q9VQ9Zg034>S9vQ26!#=X%!'[t$9\O2Q9RO5Q!$J8&8Q9tO3dQ49g035KS9wQ16f0O1Q16f1O1Q1!$?M$6f2O1f1f0!$M1'4zf3!''E$zf!&8}%S9x!#Cu$!sI,!#wI%zf2f0O2!sc&6f3O1!sA$!$Sq%S9yQ9x!sB&4O1!t$$!sB&g035i!%_-%3f0n20!#Bt&12!s-%0i2@2b!$NU$@i2A2b!''{$Ai2B1n!s1$BS9zQ!uR49ypB112@!s+$A!s+$BS9{f0Q1<Q27Q1PQ26O1S9|!%T4%26!wB%!uR$!sK%!uT$Q1<Q9|O2O3dO4i2C2H!$SL$CS9}!-68$!u5$L!$}E-g036MS9~!#Z^%<!#Z^T8Q!#BL2!#BA%!#<O%!#BA-9O1O1S:0!#ZaG9!#B@'9!#B@'9!#B@'9!#Za+:1g037SS:2Q9qO1S:3!y7%WQ2KQ1HQ2LQ!,|V$38XS:4g039aQ7cg03:jO2S:5Q:!%>F%RO3S:6!$FP%!$zT'>!$zT4!vX%;nS:!$Qs&:Q:1Q9qO4!%%74<!#D-%:!%%72!$GW$!u5$=3S:8!u5&9O2O1g03>6S::Q:1!sb$g03?>S:;!sJ&<O!&<V&!#_v$!yv$1!%:k1!xE+=!xEU9!xP4!xE&:!xE5:!#_}K:!xB+:!xB+:!xB+:!xB-=Q!x50!w\5?!w\8Q!wW+;Q:=!wW:!&3%%4;!wW:=Q!wJ%Q::Q:=!ss&!w89!%-y@>!t7&<!t735\!s=,!uZ&!%'p<!&2t2!%'p&!&4K/!we';O!%'pF<!}?%!&+52!%'p&!'Y?2F!tX0!%'pF@!%9jL!zi1?!ziU;!s1,:!zi0<!zi+:>!#O<9:?!z`2!&2''!s0$!z`%<!z`+<O1O4S:@!zc&A!zcCA!zcB=Q:A!zc:!'^X%4=!zc:A!zc/A!ss&!zc3!vy0@!vyU<!w+4!vy&=!~d5=!~dL=!w&+=!w&+=!w&+=!~d-BQ:3f1!w#51I!#>+$S:C!w0&B!s5%D!w3>>Q:B!w3:@!w3&>!v\$S:E!w6+1!w6'B!w6/B!sv&!w61!~kAB!t2&@!t2&F!~n4@!~nI>!~n:=!~n7?!~nH@!~n%G!~n:?!~n:>!~nLD!~n?S:H!~q0!zp+B!zpU>!s1,=!zp0?!zp5?!zpL?!zp+?!zp+?!zp+?!zp+Q:3f3!zm86!z^%I!v-&E!s5%J!zm>A!u{&C!u{U?!v-4!u{&@!#5h+G!uoH!&9J'!s0$!uo%@!uo+@!}a-K!|i:!'h\%4!'h>$S:L!{]+4!|i'K!|i/K!sS%!|i3!vp57!va%M!vp&F!s5%N!vp>B!vp&D!vpU@!v{4!vp&A!ym5A!ymLA!v|+A!v|+A!v|+A!v|-O!v|:!,$,%4!,#g$S:P!v|+5!v|'O!v|/O!sS%!v|0!#4e@F!t0&D!t0&Q!#4e3D!#4eHB!#4e9A!#4e6C!#4eGD!#4e$R!#4e9C!#4e9B!#4eKH!yk%S!#4h<T!#4h/!za29!se%UQ!sh3!zU0E!zU&G!zUUC!s1,B!zU0D!~G,R!zIH!&>E'!s0$!zI%D!zI+D!zI-V!zI:!'p1%4!'ok$S:W!y?+8!zI'V!zI/V!sS%!zI1!v6/F!v6&H!v6UD!vA4!v6&E!}e5E!}eLE!vB+E!vB+E!vB+E!vB-X!vB:!,+1%4!,'k$S:Y!vB+9!vB'X!vB/X!sS%!vB-!}cAJ!t-&H!t-&Z!}c4H!}cIF!}c:E!}c7G!}cHH!}c%[!}c:G!}c:F!}cLL!||%\!}c=]!}c0!z#+H!z#&J!z#UF!s1,E!z#0G!z#5G!z#L!&Cb'!s0$!z#%G!z#+G!#?U+!y|9!'vW%4!'v9$S:^!xt+<Q!$|W-K!ufUG!uq4!uf&H!#3w+[!uZHH!uZ+H!uZ+H!uZ+H!|[-_!{x/_!uO%!{x0!uv3!,-s%4!,-U$S:`!uv+=Q1P!#vv$:a!sH,O3S:bf0!y1$2!su&!s[3!vS+L!vSUH!v^4!vS&I!y;5I!y;LI!v_+I!v_+I!v_+I!v_-cQ9_!v_+c!un&OQ9!'$c$!vd;M!vd&!-K01>Q!vY%!-K/&!|z%ef0O1Q:bQ9zQ!#cB&5\Q:a!&8H&[!#c:15\!#c:':a!#c:%!#c4$!#<,&J!sM$[Q!-oX%<!sj$dO3Q:aO3Q6WQ1=Q:a!~`$!u13!'{L%4!'{-$S:d!u4+@f0!s?,O3i2D1b!xf$Df1Q5\f0O6!su5N!su&L!su&e!su+?!#6T%!s@%O3g03@BS:f!#7I=!,-g%4!,-I$S:g!#7I3!,-cH4!,-c94!,-c64!,-cG4!,-c%S:h!#7I7!,-f94!,-fK4!,-fG!%36$!}=&!x%-!v=&!+$K-!-iL-@O3S:i!tm,1If@!%5z$:j!%5z$:k!sD3=O2S:l!vW/S:m!sK3?O2S:n!sK&J!sK%o!w#3!+%5/S:p!sk0AQ2AO2S:q!w40M!w2%rO1S:sO3S:t!s[3CO2S:u!w+/S:v!sK3EO2S:w!u:1x!sH0GO2S:yQ2IO3S:zO2S:{O2S:|!wr'S:}!wu01If!#YE%~!w~&!+&75S;0O2S;1O2S;2O2S;3O2S;4O2f0Q7>Q:iQ;4g03@\S;5p!&=o,4Of@Q2Qp+04Hf8Q49O8!sV$kQ;!~4'!tB%O!x'$!s6$HQ1=f0!x3$!}c%S;6p+04GQ:jf8Q2;Q47!#lU$Q2;Q2Q!yf&6!t#$mQ;2!t#3=!t#2!w#,!t-%p!#BU$lf8Q2=!t'-=!t'3oQ;1!t'3?!t'7K!t'1EQ:nf8Q2?!t'-?!t'3}Q;0Q:p!s2$tQ:|g03B2S;7Q1=Q!yb%!#:4'P!#:4TL!s1,K!#:4/M!#=a+r!#:$GM!#:$'M!#:$'M!#:$'M!#:$+;8g03BPS;9Q9g!{z$!#:5$sf=Q2AO1Q4!uR%s!uy$:t!#84&h!vn1!|Q,O!#4_$!vx'!sf'h!#9c%!sa$:hO3e!{:$!t@$f0O6i2E1ApB212E!v{$vQ:{Q!vv&u!vv&;8Q!tu&C!tu&!y<+f=Q2C!t|+!yS,2S;:O6Q:v!y$'!#64&!x}5N!u'4!#6a+!u2'!se-!#6}+!u@'C!u@%!u;-xQ:z!u;'w!u;4E!u;0K!u;%E!u;2KO1!w@%x!u80L!u87M!u8-;:!u%0L!vK/!u%,E!u%0!tx&y!tx4G!tx+Q2HO1S;;f=Q2G!ty+;;!tr$!xN&yQ;;!#>M';;!tv/2I!to+!#?|,;;Q2I!#|8&H!#?|1;;!#?|'2I!#?|6!sd$!uI,G!uI/!$\Y$i2F2_H!tF$F!#6T$f:f1g03CUS;<f1Q2QQ2QQ49f0O5O2i2G2Hr!sU$G!s+$0!$l?0i2H3Hms!t0$!'tx$Ci2I4__rc!s4$I!s[$Hi2J4Hinv!s4$J!&`=$n211100001012!s/$0!#Fb$Ci2K3Hf!tD%K!sSEL2H!-wz$L!sRC!s+$1!sL'0!sL-122000i2M1e!u-$Mi2N4Hsok!s4$Ni2O3Hfb!s3$Oi2P3Hv!s3%Pi2Q5Hpin!uy%Qi2R4Hsc!$$h$Ri2S4Hsc!&U-$Si2T1T!tQ$Tf0O1Q2]Q5dO1Q!&$v&!%cP$[O2!&#t2!s>&!&$g+!sP+O2Q5]!&$N54!sX'!#T=?:!#Cr%8!#Gi0!&$I+5`Q!%}g2!sV,!#D0C!'3M2!#D0&!'4|/!u$'7!#D0>9!#TD:!+Ve2F!tI0!#CyF<f!%}JV5!v~&S;=!%[o&!%VA&7Q8}O3S;>Q!%wm'!%V++GQ48Q6HQ6EQ6JO4S;?!$3''3S;@O3S;A!%\T+7!%up1:Q!%uk+6XQ6\Q6_Q!%s326cQ!%pA-!%ecS8!w7$A!%ZF<9K!%Z>97Q8}!%m<$S;B!v5&;>Q6FQ;@!uK0!%m?,6O1!s0,f8!%m?/!sB$C!y<3!%m?A8O!%m?;6O1Q!%m#06!%m#-6sQ!%iB,!+^,$40!v]YL!%i:?8v!%i:>!ve%F!ve$C!ve,!yA,f!$8I&6i!sQ$EO2S;D!s4'JO2O3S;E!sx3;?O4eQ!%^r$;>O2S;F!%^q$!%]8+!sN$!%]n';AO3O4S;GeQ;GQ!%^g18Q8vO3S;H!sV&;?Q7:O3S;I!%^308Q8vQ;IO4S;JeQ;JQ!%^-1;!%^-$;KQ!%^-<;!%^-$;L!%^-$;M!sG6AO2S;N!%\{$;O!sG6!vC$P!%^-$;Q!sG6JO2S;R!%^-$;S!sG6OO2S;T!t1&U!sG52!u?$V!#O2$;W!sG6=O2S;X!#4i-S;Y!sN6?O2S;Z!#4y-S;[!$u1$;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2fPQ7>Q;MQ;b!%^9$;OQ;a!%^9$;QQ;`!%^9$;SQ;_!#R%$;UQ;^f?!s1$WQ;]p+043!s4$YQ;\p+042!s4$[!%^-$41!%^-A!x;$!#Ir+;!#Ir%9\!#Hf$9]!#H<%c!%\P5;!%Z+&;cQ!%\H4;N!sD-!%\6$;d!sG0P!sG-!%\-3;R!sD-!%[~3;TQ!ss2V!sU,!%[~4!x7$!ss'!%[v3!x,$!sD'!%[n?;eeQ;eeQ7`Q;c!vN%7cO3S;feS;gQ;fQ7>Q!%Uv$!%UU$!%U948O2S;h!%<8%8!%P7$;iO2S;j!sQ37O2S;k!sQ&7!%U9$;lO2S;!s|0!#5[%9!#JT$nQ!%U9'9!%U9&;oO2S;!%VA/Q:0O2S;qQ1\Q:0Q7yO2S;rO2S;s!z{&tO2S;uO2S;vO2S;wO2S;x!%TuF!%::7Q84Q!%RY1!%7O8kQ;xQ!%RY0Q89Q!%Nc123!t39<Q8=f0Q!%KN+!sO3!%KN';wQ!%KNH[!t89@Q!%HW6[!t<7;jQ;v!s/$hQ;i!%9s3p+04:!%HW':!}z$!tB9CQ!%F%0:!sY=!tH&mQ;u!s/$kQ;!u^'8EQ!%CS,9!%CS'9p+041!tH9HQ!%@k09!sY=!tH&pQ;t!s/$nQ;!%KC3!%@k&;O!%@k/;!#=^$!xJ:JQ!%>=3;!%>=,!sc9!t\&s!$pz%;qQ;r!wH4!#U[+!/U=$;y!$yA$;yp+040!t]9MQ!%;_,;y!sU;!%;_AQ8OQ:1!%9^$;!%$y%;z!%8;9:1!%9^$;!&xn%;{!sO>>O2S;|!sO&|!sO>BO2S;}!sO&}!sO>CO2S;~!sO&~!%9^9:1!%9^$<0!sO%<0!%9^9:1!%9^$<1!sO&!%?g$!%9^6<2eQ<2eQ8YQ:1Q8cO2S<3eS<4Q<3Q!%72:!yr$}!s0'!#\8$;!#\8';O!%72'<!%A7$Q<5!%/%%S<6pB!%7&?!t&F!%7&,<!/\V$Q<7!%4t&<8!t/%S<9!t2_!%7&$<:!t,&:!t,+;!t,'<!t,^!%7&%<=!t,&=!t,+!'#9%S<?!#8z$<@O2S<AO2Q1CQ!%6}';!%5[%<6!%6&,<9Q<A!sM$t!tM,!sM%8!sM/<Q<@Q!%6x-!sM+;!sM/?Q!%6x1!sM+>!%6xCQ!%6s'>!#cxT:!s1,9!#cx/;!#cx';y!#cxG!wOD!#cx&<B!%6s&<C!wY&C!%6sB<B!%6s/<D!s_&D!%6?B<B!%6s&<E!sZ&E!sZF!%6s%<F!sZ&F!%6s;<GeQ<GeQ8|Q:=Q8~O2S<HeS<IQ<HQ7>!%2Q+<!s~$!%2Q-!%3F$iO3S<J!%2I$<KO4S<LQ!%31-!s^$9;O4S<M!%2b'!%2W41iO!%2W-Q9>Q!%016]O!%#xn!%01Y1iO!%01j!um+!#YC,!%01;]O!%#wA<B!%01$<N!%4#%!w+&<N!t7,!%#t%<BQ<J!%#t5<KO3!%#q+!xc%q!sB-S<O!%#q$<BQ<O!%#q4<Le!~p$M!#>$%9EQ!%/]&Q9GQ!%,702!#@u89IQ!%&i021!upG@O2S<P!%-[%!up'P!%&f3<B!%&f/!%&X-!zj%N!uW+!%&J6<M!%&J&Q!%&E'!s^$!%&1$<KQ9QO3S<QO4S<ReS<SQ<RQ!%%}+Q!%%x-48Q!%%o'S<TQ2!%%;+!%%b09XQ!%%4$S<U!$jX%<Qp+04?Q:?Q5kQ:@!%#?/=Q28Q!%#:%_O1S<VQ!$zj'!%#:,!&X/%!-tM$<W!s<&!%#B'!%#:'!%#2'!%#&'!$~z'!$~r4!$~j+E!s/'J!t>,5wO1Q9fO3S<X!#770!#7A,!$-I%Q9iQ!$qP'<JQ9kO3S<YQ!$q0,9pO9S<ZQ;IQ47Q!$n[3!s@$O4S<!$-'%9sQ!$nV1<TQ<UQ!$nQ4:?O2Q<QO5S<\!#bO'8Q<[!$nT$Q!$j_<Q9~Q:BQ:2Q<ZO1S<]!$hJ7Q:4Q:5Q<]O!$h6'<^!#Rh%2TQ:DO3S<_!$DP;>Q:BQ<Z!$8:'!$WF,!$[V'BQ:8!tR&`O!$WN2;!s@&aO!$g]NA!#=9T=!s1,!$\&%!#=9%>!$5A4>!$5AK>!#=E'>!#=E'>!#=E'>!#=E,bQ!wH0!w'/!#\+$!'hF%S<c!w4<?Q<b!w4/!#m#,!'kz%4!'k\$S<d!wN4<bQ!wF,<b!sv&!w>9!#n;5!$[\0`p!$[\-!$Xt1!z=,K!uk=:JO3S<e!ub<A!sd$!yp-L!yp5K!uH-!$TM&!uH4!tZ'OQ<]!$`@,!tZ+:CQ:NO3S<f!tZ<B!sd$!tZ-!$R'+!$_l'O!tZ/!$R'%!tZ2!vt7Q!vt4!$Qk'!$O$1!{c+F!{cUB!s1,A!{c0C!{c5C!{cLC!{c+C!{c+C!{c+C!{c-gQ<]!$\m,!wB,!$\d&!,<v%S<h!$QC=:V!wK0!$O,+!$ZN'V!wK/!$O,%!wK3!tQ3!$ZE&!-O,%S<i!tQ<FQ:X!tQ0!$M<+!$W{'X!tQ/!$M<%!tQ0!xt7Z!xt4!$L|'!$J91!u10UQ:\O3S<j!u$<IQ:_!u$0!$H@+!$RZ'_!u$/!$FD%!u$1!sx/JQ:c!sx0!$Ee+!$P8'c!sx/!$C]%!sx-!ux7e!ux4L!#zIH!/fN2!#zI&!-Mz/!{U'KO!$?SF!069$<!,iq2D!$-J,!s>/F!tX0!#zXFP!$hB?<lO!$Os7L!~^&N!~^UJ!s1,I!~^0K!~^5K!~^L!-M#'!s0$!~^%K!~^+K!~^-m!yH0!#::+!$O\0O!uOUK!uZ4!uO&L!uO+<k!uCHL!uC+L!uC+L!uC+L!uC-n!#<6-!$9?$!{D1!u\%!$Ge+!$OB$_O1S<op!$Gm,S<p!$OB2!s[2!$4,$<V!t=';8!sf&!$M:&S<q!tE1!#>Q,Q!#>Q%O!#>Q%r!t&+>Q!tW%!s@%O!$M@/<p!$M@/`Q<o!$M@&_O!$M@1`!$4B'<o!$M@=_Q!$M@+_!$M@$<o!$5q'<o!|&$!u43!,Er%4!,ET$S<s!u4+!$M@%!,Em&!v_$DS<tf1Q5`!$M>8R!ss&!/jH$S<u!ss+?!#3t%!/jb'!$M9?!-MZ%4!-M<$S<v!#4d3!-MVH4!-MV94!-MV64!-MVG4!-MV=4!-MV94!-MVK4!-MV?S<wO!$M95!wz/!v=&!,Jj-!$M%$!$Li-!$L_'!u}$S<x!sA-!$LU&N!sA%y!vC3!,Jp/S<z!sa-!$LK0!,Js5!$L8'!w]2!$L''!w]%:z!ue'{!u~%S<|!vL0!$K\'!,Jy5S<}O2S<~O2S=0O2S=1O2S=2O2S=3!$K_'=2Q!$KZ1Sf@Q!05O5PO3O3S=4p+04L!$Ks%S=5!sm$kQ=!$Ip0S!$Kv$!$K`$K!$K`7=!->m&6S=6Q7>Q<xQ=0!sl3!$Kc7!vR$!};%p!#>^$!$Kc5!t-/7!t-$yQ<~!t-3!$Kf7O!t-1I!$Kf7!t-/8!t-$|Q<}Q<zg03DaS=9Q<{g03E@S=:!,x%1!y#&2S=;O1S=<!#Zo&zQ=;!s>%=Q=:Q31O1S=!%e6&3!x#$?g03EeS=@Q1[Q1aO2S=AQ!'id$1[O2S=B!sU&1a!#d0$1Y!#x$$!y-'000S=C!sK'!sY$DQ3mg03FMS=E!s}%!%CN$0000i2U2Ha!v&$US=FQ!sS$!sd'!s~/!sF$GQ!tg&iO2S=HQ!t\,i!t\,j!t\3I!s|&!tL&i!tL,!tF'J!tF1j!tF3K!#d7&NQ3nQ6vQ6wQ1C!&v%&hO2Q6z!s7${Q6yO3O3Q!&v09!,@6%qf!'q6'O4S=L!&vE`UQ6YQ!&v5'S=M!#eR+!su\!&}u+=N!suC!&wA9=MO6S=O!&BW+4O8O8!#fNO70Q7!$@:%f2!#9#,!&vx'=Pf4!x[/!w}-!#fk+7!#|0&XO1f7fRfVO!tA%9i2V7__sat97!s7$Vi2W!s7&8!s7$Wi2X!s7&!#dP$Xi2Y8!s7$10!$G0$Yi2Z5cstr!s5%Zi2[4cstr!s4$[O2i2\2Hc!uM$\!$Kj+Q;<f1Q=4!$Ke-!sJ$!$K_%S=Q!#|B0!su$!$K[%!s+$!$KS%!s+$J!$JJGK!sLH!$K>c!tl$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Si2]2T!um%]!$Jc&;=O1!$BM,!$EL4!'=:,48Q!'=5%MO4S=R!$EU,=SO3S=TO3S=UQ!$CG1=TQ!$?r-6KQ=Sf0!tK$E!&|k/!$@K$!&|k,;>Q!t4,f4!&}d+!$@@+MO!&}Y2!sl$=RO4eQ!$@4&!$@6<=!&w|$=VeQ=V!$@6%!$?~'=RQ7;O3S=W!$?~5=WO4S=XeQ=XQ!$6i$!#~}$!#sw$!#jK?2RQ<!vI$YQ!#i{TaO1S=ZQ!#i{6!#in}MQ!#i[K!#iM5=[Q=W!#iM7!s@$O4S=\!#iM:!vC%!#i1/=\!#i1M=[O1S=!#i1?=!#i1,=^Q!#h{B=[!#h{D!tD%_!#h{5!s@%`!#h{I<bQ!u20=^Q!#f\B!tm-!#fB8!te,!#fB&!t]:!#fBC!se$!#fBF!u:4!#f4A!w%/!#f47!vy-!#f4%!u:4!tL'OQ=!#f4-=^Q!#e~B!tL/!#e~7!tL-!#e~%!tL2!#e~C!vX$!#e~=<gQ=!#cv-=^Q!#c_B!u+/!#c_7!u+-!#c_%!u+3!t:,!#cHA!t:/!#cH7!t:-!#cH%!t:0!#cHC!v>$!#cH==^Q!#c:B!tr/!#c:7!tr-!#c:%!tr1!#c:3!sx/!#c:7=!%#q3!sx-!#c:C!uj$!#c:'!#`R<<m!tX0!#^J4<n!~B/!#\N%!tX0!s`%!#\N2aO1S=ap!#\N-=b!#\NG=Z!t=$!#\92!#[w/!t$%!#[w6=!%&90bQ=!%&9'a!#[w2b!#[w'=!%&9>a!#[w,a!#[w$=!%&9+=aQ!#[3$b!#[3,!#Zq0!wS$!#Zq=!#ZW0!sT$!#ZW'!#WrF!sX$!#Wr'!#To0!#T4-!#SR-!#RV-!#QZ0Q=9Q<{Q=<Q==Q=>Q=?Q=AQ=CQ=FQ=GQ=HQ=IQ=JQ=Kp-0!#Ms9!#Mh'x!w5$cO2O3Q6y!#Ms<!#M^D!#M1D!#L::NO6!saC!#LY,!&f9qU!'MG/!&iB-T!#Mi$!#MkHi2^4__p!xy%^!w?,70Q73Q=PQ1Wf4Q1Xf3!$kU%f6!#Mr7!#Mx1!s+$^!#M~%!#SG$!#N+&O!#N83!{+$O!#N+$!#Mh$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!zx&\Q!#M#~!#M#~!#M#N!sp$]f0O1n10212D12001021112M1112B!sN$D!s+$!tL%T!sTK!$pL@2!#IP%0!~`$!#3Q,!'|d$o!$gg%!~~'!#g1?3!,2l2!'|d&!,4C/!#cl%!'t+/!#g1<0!#g1<3!-Z12F!tU0!#g1F4!$pFHei2_3C4!#Uq$_i2`3C9!$z-$`i2a3C5!s3%ai2b2H!xe%!$vW$<i2c3P!}D&ci2d3P25!s3$d!ysB<i2e3P24!s3$e!sSEf3P2!#b9$f!sSEg2P!uR%g!z{7!sR1h2P8!s2$h!sR?!ub%i2U!~-%ii2j3UP!~A%ji2k3UH!zM%ki2l2U!{o%li2m3MZm!s3$!s+%Ti2n3MH!s3%n!s9'o3MP!s9%o!s9'p3MW!s9%p!s9'q3_H9!ty$qi2r3HG!$|>$ri2s3_H!u;%s!ugEt3_H!#67$t!sSEu3_H!xL%u!sSEv3_H!xl%v!sSC!sF+0!ss;w3_H!y4%w!sSEx3_H!y4%x!sSEy3_H!y5%y!sSEz3_H!&%z$z!uwE{3_H!s3%{!sSC!s+$F!z1E|3Hfl!s3$|i2}4ROD!#6]$}i2~4RODS!s4$~!s:%!s2%i303HINpB0130i314HOUT!s4$1!ufD325Hstrm!sU$2!uhD333HPB!sS$3!sSE43HHD!sS$4!sSE53HPV!sS$5!sSE62HW!sR$6!sRE72HS!sR$7!sRE83Hsp!sS$8!sS=i392RFpB2139i3:2Ch!s2$:i3;2C!}t$3;i3<2Cw!s2$<i3=3Hol!s}$=i3>3Hao!s3$>!weE?4Eout!sT$?!sTE@3Ein!sS$@!ubEA2Lh!sR$A!sREB2L!v5%B!sREC2Lw!sR$C!{TD3D4HGOT!vE$Di3E3HR!s3%Ei3F2HC!sm$F!t#$xi3G2M!s2$3G!|{Hy!sLH!~DE3H3HR!tY%H!sSC!wiC!s+${!sLHF!x]EI2Zs!tf$I!sxG3:!v/G3;!sLH<!xJC!v{%i3J2MP!sX$J!w/EK2M!}`%K!x%H!#6rCi3L3Hpb!sy$L!syHF!syEM3Har!sy$M!sSEN3Hsc!sS$N!sS'1!{s<O4El!'wO$3Oi3P3Eh!s3%P!xxEQ3Ew!sS%Q!sS=i3R3HS3!sM$Ri3S3HRZ!s3$S!t/ET2H!#8E$T!u>+0!u>;U3Had!sS$Ui3V2H!#4@$Vi3W4Hbuf!s4$Wi3X2H!#3-$Xi3Y3P21!s3$Yi3Z3P19!s3$Zi3[2P!s2%[i3\3HRG!s3$\i3]3HDI!s3$]!ts$Bi3^3!t,'^i3_1X!s1$_i3`1!#:~$`i3a2m!t6%ai3b4reg!vT%bo").
Qed.

(*         (E14c-P): +0xa4: a0 := strm->adler, a1 := next_out, a2 := n, jal crc32 (ra := +0xb4) *)
Lemma rb2c_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 19 = zw buf -> getr regs 21 = zw n ->
  0 <= buf < 2 ^ 63 -> 0 < n < 65536 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xa4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_crc32) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw buf /\ getr R 21 = zw n
    /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0xb4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P19 P21 Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) C96.
  run 6%nat NoDirs [RVal (EVar 37)] [(22, EVar 34%nat); (19, EVar 35%nat); (21, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 65536); (37%nat, 2 ^ 64)]
    [strm; buf; n; cs_adler (ds_strm X)] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x370 (adler32 returned): j +0xb4, strm->adler := a0; on to +0xb8 *)
(* ------------------------------------------------------------------ *)

(*         (E14c-P): +0xb4 (crc32 returned): strm->adler := a0; on to +0xb8 *)
Lemma rb3c_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xb4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X A HDI HRG P9 P10 HA. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(22, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler DPImg.psegs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma rb3_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x370)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  (* 1.4: +0xb4 is a stop of dsCp, so the j stops there and rb3c_blk does the store *)
  intros regs m1 m X A HDI HRG P9 P10 HA. pose proof HDI as HDI0. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(22, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  assert (HRG1 : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R) by (hregs_via HRG Hfr).
  assert (Q22 : getr R 22 = zw strm) by (reg1 HR Hfr).
  assert (Q10 : getr R 10 = zw A) by (reg1 HR Hfr).
  destruct (rb3c_blk R m1 m X A HDI0 HRG1 Q22 Q10 HA) as (R2 & Hms2 & HDI2 & HRG2 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xb8: next_in += n, total_in += n (s4 = zext n); +0xd0 (1.4): s6 = strm, s3 = next_out (reloaded); on to +0xd8 *)
(* ------------------------------------------------------------------ *)

Lemma rb4_blk : forall regs m1 m X n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 20 = zw n -> 0 < n < 65536 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  let M := wbytes (wbytes m (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + n))))
                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + n))) in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (rb_io (ds_strm X) n))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
    /\ (forall r : reg, reg_in r [10; 11; 19; 22]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X n HDI HRG P9 P20 Hn Hni Hnl Hti M. subst M. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16. zs_cell Zs (@zsl_next_out) C24.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 38)] [(22, EVar 34%nat); (20, EVar 35%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64); (38%nat, 2 ^ 63 + 1)]
    [strm; n; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
  replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm X) + n) with (INP + (cs_next_in (ds_strm X) + n)) in Hms by lia.
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + n) (wrap64 (cs_total_in (ds_strm X) + n))) in Hms
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + n))
                0 8%nat (INP + (cs_next_in (ds_strm X) + n)) HDI
                (zsl_upd_next_in DPImg.psegs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + n) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 _ _ (rb_io (ds_strm X) n)
                16 8%nat (wrap64 (cs_total_in (ds_strm X) + n)) HDI1
                (zsl_upd_total_in DPImg.psegs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + n)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  ex1. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDI2 | rewrite ss_ss; reflexivity]|].
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xd8 (the copied bytes at next_out = s3; 1.4: len in s1, zero-extended in place): next_out += len,
   avail_out -= len, total_out += len (the emit, DeflStoredCall6p.emit_finish); on to the loop test +0x100 *)
(* ------------------------------------------------------------------ *)

Lemma b7_blk : forall regs m1 m X len (src : arr) (so : Z),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> getr regs 22 = zw strm ->
  getr regs 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  0 < len < 65536 -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  cells DPImg.psegs m (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) 1 1 len
    (fun i => bnth (fbytes (arr_get src) so (Z.to_nat len)) (Z.to_nat i)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x100)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) (arr_slice src so len)) (cs_avail_out (ds_strm X) - len))
                                           (wrap64 (cs_total_out (ds_strm X) + len))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [9; 10; 11; 19]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len src so HDI HRG P27 P9 P19 Hl Hla Hso Htot Hcl. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_out) C32. zs_cell Zs (@zsl_total_out) C40.
  pose proof (wf_ao _ HWF) as Wao.
  run 16%nat NoDirs [RVal (EVar 37); RVal (EVar 38)] [(9, EVar 34%nat); (22, EVar 35%nat); (19, EVar 36%nat)]
    [(34%nat, 65536); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63 + 1); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X)] X.
  rewrite DeflSlow6_2p.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6p.emit_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X src so (Z.to_nat len)
                (cs_total_out (ds_strm X) + len) HDI) as HE.
  cbv zeta in HE. rewrite !Z2Nat.id in HE by lia.
  specialize (HE Hcl ltac:(lia) ltac:(lia) Hso ltac:(lia) eq_refl).
  ex2. split; [exact Hms|]. split; [exact HE|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
