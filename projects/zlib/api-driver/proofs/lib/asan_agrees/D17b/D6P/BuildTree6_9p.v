(*                   (zlib 1.4): the P twin of flush's 1.4                  (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_6p BuildTree6_7p BuildTree6_8p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_9p () := KReplay.lz_vm "#$|tC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arr!stV4D17b3D6P=BuildTree6_1p2CI!tif>!sz+M!tx$bt_upd!x4>Z02!vR25Logic2eq!vl/!s^6!vhn7arr_len!sxf9!ur+5tsize!wgk8p6GCREGS!vL83and00C9!t:T2E17BitsLib2BR!t{[2DP5DPImg5psegs!uj_:TreesRod6pAtrees_rod_clear6p!uWY6MemRel9!s7$_out!|CnGB!tb`6mappedC56Stdlib6ZArith6BinInt1Z3sub!|,:x00I8!tIT6CatSim6msteps00C!siU8PropExec4mkstK!#5jC!#7#,!u7-4True01!wQ_6Segs6p7s6p_romC=!xDi9p3FXG4Walk6PhaseI5HREGS!#4s?1!tL}3GI9!y{Y=GenCodesModel2NC!#:<;4bool!#3GZ9SymEx2Tac6reg_in!|nm5CLOBIK!u,A2!{'`getr!#67`3BRH!}x<2le!~<=add!tIY8DSLayout8dsl_SIZE!t3=pow!t3b=p_pending_buf!#4>8or!yU[!#5a%;sub_franges!wVa6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!#?Ho9tree_len!toc9dsl!xQ$AC!#?D7notK!#FWB2!tRY<!~N+Lib9BRT_cells!ya`5!si%!w1o4toff!uz<3nat!#Jb-!sE71!#F,qget!vC`4cell!wzf7dsc_off!sqf8BRT_descI!vIe<DeflateState7!|7$id!#JRg!y',:toff_!#I]$!#6};mul!#8k=tC!uar8sd_elem!~q[!#HM&3SDA!#I>i3R6pK!x@{!#E482eq01!tB|2!t$|3!#6~78eq_ind_r!xBb;sdesc_!#5tZ!xJ79trod_ok!#NZZ!z--TP!sicEXP!|]s=sd_extra_base!t+wmax_length!#G]l;!~`$_range!s|ntsize!#3d%!s|m!#96%_val!s|m9SDA!uvs9STP!sz&!zga@!#UL$_rod_apart!#8o;>pow_pos_nonnegI!#SP<0!sj<:pow!sf&!#M_<list01I4!sj&9micromega:ZM!s1';!t#%!uf$!#cp=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#FV<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#UmA1!sxA=!sx0C!zN<4find!vDE!vgF7!#3=a5tr_lo!skfhi!skb8tr_sdesc!ukE4!t9Y:!#\B$Expr2zw!#@;dApi6p:call_frame!yR,5Lists7ListDef6Forall02I!#MrX!u,%8sideco!#kZ\!sn+c_deno!#OPY!#`#+3mkEC!#QU;app!#8hA2!tOc6NoVal!#>um3stF!v4dF0'K!xVi5K!{Mc4e!#6k$!sni>!snj1!v>j3!sn`6region!t\l1K!$#i?5Instr;branch_!u6%C<!zxi!#lN,8pb_read2!#Aa?!#=_I5!sMI!#>xE5!#jm^3rdn!#aaC1!$+0:?!s<26BvBase=bytes_le_to_Z!#9Gded!w8@3!#@_E6!#97B1!#8G_9scs!#8Hh=!t^%_of_rev!#X{73a!{y$!#37h3!u#c7pins_ok!#Hd<prod00I!t~i0K!t6A!|?7!#M&:2!}:D5Psatz06!sOK2!tLN1!s{K5!sOK7!#>q+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#dg<;le_preorder!xz<:comparison!x8>!sL/!wjL4!#6$=3Pol!$8g>1Z!{n[!#4U-vv!|Zc8vb_goals!v_<3nat!#j4g;LmatchModel8pb!#Xv^7TreeMem8hv!#Za[!tm@wb!#[ap6pA!#aZ$view_bound'!#Fhl8stree_dl!yhd3vf1!yidf!yi&!#86crg!so$I!#DGf!#M}`7flat_ok!#M8<snd!t0`6sok!t/@fst!#AKJ>Riscv!sE+8store_ok!wWc>symex_!su+!#5U4;Zify!#8G+w_iff_rev!#bu2Peano2le!#_`7!sk/5mkre!#uu<6of_na!#dL34Znat5Nat2Z6inj_leC!$9;?;bv_unsigned!t_B7!uL&!sMB9and_morph!#qf8!v6%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w2Eapp!w2=to!w2$!~}c!~4&!~}d;!zL&ound!#N:u4stC9!#P\_9sym_state!#Gbk9!snj<!#6R`sentry00K!slg1I!w'j!#81`3run!zQd!uH$!t]%!#7p;6!#wr$!$Q0=N00!#4^@5bv_eq!#:p`regs!#8b[!x1+_reg!#>#dchanged!sndsr_pi!$:JZ!uJ&5sr_i!#=bainv!vyc4s_pc!sh`9mem!#Ux^!v-+_log!#[8U7CatExec6wbytes!#ZpRZ_to_le_!sc%!#5Mb6szwrap!|eA4BvWf!$2L9x01!$0H;tra!z3b6s!$<]$!$OI|NCX!tpY!$Au4other!y#^D!#5W$_!xPf!$H_&@!$IQ,_mono!sua7BR_eqs!$<%f!$c51<!$c5$_cong!$6kbB!$]T1_w!$PuZRomRead<wr_ok_w!wW_!sq&:!sq%!#Fa$!|E66!$9g$!|CZ!$E6$@!s7$_out!u%`!st&A!yY/later!tka!su/here!|?WStoreOk<!uU%_grows!#3&|:PRE9_write!#K]Beq_iff!tY}4PRE9!#KP<modulo!#[;q2pb!x`Y!$^C05gcode!#KWu7eqm_mul!#n:E7!$7m75False00!tjv<eqm_add_comm!#u_veqm_sx16!vv{add!#4V75proj!$S_m6wrap16!z#g7NC_spec!srg8NC!#ef^!#HQ+:!$ev$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variable (t : tree_id).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation SDA := (SDA R6p).
Local Abbreviation STP := (STP R6p).
Local Abbreviation EXP := (EXP R6p).

Hypothesis HH : BTH F mem0 mem S p PBL ds ra sp.

Let Hret : ret_ok ra := bth_ret _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := bth_L _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bth_FS _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 144 := bth_fr _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := bth_br _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := bth_rod _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 144 <= sp <= 2 ^ 63 := proj1 Hcf.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation GB := (BuildTree6_1p.GB S sp).
Local Abbreviation CI := (BuildTree6_1p.CI F mem0 S p PBL sp).
Local Abbreviation FRM := (BuildTree6_1p.FRM sp).
Local Abbreviation stree_dl := (BuildTree6_1p.stree_dl t).
Local Abbreviation stF := (BuildTree6_1p.stF t).
Local Abbreviation L1REGS := (BuildTree6_1p.L1REGS S sp t).
Local Abbreviation X0 := (BuildTree6_1p.X0 ds t).
Local Abbreviation L1 := (BuildTree6_1p.L1 t).
Local Abbreviation tsize_elems := (BuildTree6_1p.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6_1p.elems_range t).
Local Abbreviation dsc_off_val := (BuildTree6_1p.dsc_off_val t).
Local Abbreviation SDA_range := (BuildTree6_1p.SDA_range t).
Local Abbreviation STP_range := (BuildTree6_1p.STP_range t).
Local Abbreviation EXP_range := (BuildTree6_1p.EXP_range t).


Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [BuildTree6_1p.stF].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6_1p.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac open_ci_gen thin HC :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrP.d_static_l_desc | TD => AddrP.d_static_d_desc | TB => AddrP.d_static_bl_desc end) with (SDA t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in let Cml := fresh "Cml" in
  destruct (sdesc_cells R6p _ _ trod_ok6p HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hdo := fresh "Hdo" in pose proof dsc_off_val as Hdo;
  let Hsda := fresh "Hsda" in pose proof SDA_range as Hsda;
  let Hstp := fresh "Hstp" in pose proof STP_range as Hstp;
  let RODS := fresh "RODS" in
  pose proof (mapped_rod_apart R6p _ _ S 5968 trod_ok6p HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rod_apart R6p _ _ (sp - 144) 144 trod_ok6p HRC MF ltac:(lia) ltac:(lia)) as RODF;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODF;
  (* [comment removed for export] *)
  lazymatch thin with
  | true => clear RODS RODF HD Cst Cex Cbase Celems Cml Cdyn Csd; try clear HPB'
  | false => idtac
  end.
Local Ltac open_ci HC := open_ci_gen false HC.
Local Ltac open_ciT HC := open_ci_gen true HC.


(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold BuildTree6_1p.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clear_wr R6p _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [assumption | reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
                          | split; [ rod_tower HRC MS MP MF
                                   | split; [ ag_tower HAG
                                            | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                              repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.


(* [comment removed for export] *)
Lemma pb_read2 : forall m P n (a0 : arr) i a,
  cells DPImg.psegs m P 2 2 n (arr_get a0) -> 0 <= i < n -> 0 <= arr_get a0 i < 65536 -> a = P + 2 * i ->
  exists bs, rdn DPImg.psegs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb a0 i.
Proof using .
  intros m P n a0 i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small DPImg.psegs m P 2 2 n (arr_get a0) i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
Lemma eqm_add : forall M a a' b b', M <> 0 -> a mod M = a' mod M -> b mod M = b' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb.
  rewrite (Z.add_mod a b M HM), (Z.add_mod a' b' M HM), Ha, Hb. reflexivity. Qed.
Lemma eqm_add_comm : forall M a a' b b', M <> 0 -> a mod M = b' mod M -> b mod M = a' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb. rewrite (Z.add_comm a' b'). apply eqm_add; assumption. Qed.
Lemma eqm_mul : forall M a a' c, M <> 0 -> a mod M = a' mod M -> (a * c) mod M = (a' * c) mod M.
Proof using . intros M a a' c HM Ha.
  rewrite (Z.mul_mod a c M HM), (Z.mul_mod a' c M HM), Ha. reflexivity. Qed.
Lemma eqm_sx16 : forall a a', a mod 2 ^ 16 = a' mod 2 ^ 16 -> szwrap 16 a mod 2 ^ 16 = a' mod 2 ^ 16.
Proof using . intros a a' Ha. rewrite szwrap_eqm by lia. exact Ha. Qed.

Ltac eqm16 :=
  first [ reflexivity
        | apply eqm_sx16; eqm16
        | apply eqm_mul; [lia | eqm16]
        | apply eqm_add; [lia | solve [eqm16] | solve [eqm16]]
        | apply eqm_add_comm; [lia | solve [eqm16] | solve [eqm16]] ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition VB9 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 16); (39%nat, 65536); (40%nat, 65536); (41%nat, 65536)].

Definition stC9 : cfg :=
  CFG BuildTree6_6p.FB6p [] [EVar 1%nat] [(addr! (AddrP.f_build_tree + 0x83c)); (addr! (AddrP.f_build_tree + 0x868)); (addr! (AddrP.f_build_tree + 0x880)); (addr! (AddrP.f_build_tree + 0x888))]
      [AV (EVar 32) 2976 2 4 (ELit 0);
       AV (EAdd (EVar 33) (EShl (EVar 36) 2)) 2 2 1 (EVar 36)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC9 VB9 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.
Ltac side_closer ::=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; lazymatch goal with
                  | |- exists bs, rdn _ ?m (zw ?a) 2%nat = Some bs /\ bytes_le_to_Z bs = pb ?a0 ?i =>
                      match goal with H : cells _ m ?P 2 2%nat ?len (arr_get a0) |- _ =>
                        eapply (pb_read2 m P len a0 i a H); [lia | arr_range_auto | lia] end
                  end
            | nf; symex_read_auto
            | nf; vfix; symex_read_auto
            | nf; vfix;
              lazymatch goal with
              | |- exists bs, rdn ?sg ?m (zw ?a) ?w = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
                  match goal with H : cell sg m ?a' w (arr_get tt i) |- _ =>
                    first [constr_eq a a' | replace a with a' by lia];
                    eapply (cell_read_at sg m a' w _ _ H); rewrite Z.mod_small; [reflexivity | cbn; arr_range_auto] end
              end
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | intros; first [apply BuildTree6_6p.extra_view_bound' | nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]] ].

Local Ltac reg1G HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf; vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Local Ltac regsG HR Hfr := repeat split; reg1G HR Hfr.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6_1p.stF] in T in symex_recast H T'.

(* [comment removed for export] *)
Local Ltac ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
             | split; [ rod_tower HRC MS MP MF
                      | split; [ ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

Section PhaseI.
Variables (DL HP : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation WI a := (U a DL HP 1 HM DP BC OL SL MC).
Local Abbreviation GCREGS := (BuildTree6_8p.GCREGS S sp t MC).
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.
Hypothesis LBC : arr_len BC = 16.
Hypothesis RDL : forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536.
Hypothesis LDL : arr_len DL = tsize t.
Hypothesis Hlen : forall i, 0 <= i <= MC -> 0 <= arr_get DL i <= 15.

(* [comment removed for export] *)
Definition NCX (m : word -> option byte) (nc : arr) : Prop :=
  forall i, 1 <= i <= 15 -> cell DPImg.psegs m (SP + 8 + 2 * i) 2 (arr_get nc i).

(* [comment removed for export] *)
Definition GI9 (m1 m : word -> option byte) (a nc : arr) : Prop :=
  CI m1 m (WI a) /\ arr_len a = tsize t /\ NCX m nc /\ arr_len nc = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536).

(* [comment removed for export] *)
Definition IB (R : bvmap 5 word) : Prop :=
  getr R 18 = zw T /\ getr R 2 = zw SP /\ getr R 11 = zw (SP + 8) /\ getr R 12 = zw (MC + 1) /\ getr R 13 = zw 1.
Definition IBP : list (Z * expr) :=
  [(18, EVar 33); (2, EVar 34); (11, EAdd (EVar 34) (ELit 8)); (12, EAdd (EVar 37) (ELit 1)); (13, ELit 1)].
Definition HREGS (R : bvmap 5 word) (n : Z) : Prop := IB R /\ getr R 10 = zw n.
Definition HP9 : list (Z * expr) := IBP ++ [(10, EVar 36)].
(* [comment removed for export] *)
Definition RREGS (R : bvmap 5 word) (n len code res : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 14 = zw (T + n * 4) /\ getr R 17 = zw (len + 1)
  /\ getr R 15 = zw code /\ getr R 16 = zw res.
Definition RP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (14, EAdd (EVar 33) (EShl (EVar 36) 2)); (17, EAdd (EVar 38) (ELit 1)); (15, EVar 39); (16, EVar 40)].
(* [comment removed for export] *)
Definition WREGS (R : bvmap 5 word) (n v : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 14 = zw (T + n * 4) /\ getr R 5 = zw v.
Definition WP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (14, EAdd (EVar 33) (EShl (EVar 36) 2)); (5, EVar 41)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PRE9 (m : word -> option byte) (k : Z) : Prop :=
  forall i, 1 <= i < k -> cell DPImg.psegs m (SP + 8 + 2 * i) 2 (arr_get (NC BC) i).

Lemma pb_blc : forall i, 0 <= i < 16 -> pb BC i = arr_get BC i.
Proof using RBC. intros i Hi. unfold pb. apply Z.mod_small. apply RBC. exact Hi. Qed.

Lemma PRE9_write : forall m (k : nat) a0 v',
  PRE9 m (Z.of_nat k) -> (1 <= k <= 15)%nat -> a0 = SP + 8 + 2 * Z.of_nat k ->
  v' mod 2 ^ 16 = gcode (pb BC) k mod 2 ^ 16 ->
  PRE9 (wbytes m (zw a0) (Z_to_le_bytes 2 v')) (Z.of_nat k + 1).
Proof using Hmc Hsp RBC.
  intros m k a0 v' Hnc Hk -> Ev. pose proof Hsp as Hsp'. unfold PRE9 in *.
  intros i Hi. destruct (Z.eq_dec i (Z.of_nat k)) as [->|Hne].
  - replace (Z_to_le_bytes 2 v') with (Z_to_le_bytes 2 (arr_get (NC BC) (Z.of_nat k))).
    { apply cell_write_same; cbn; lia. }
    apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16). rewrite Ev.
    rewrite (proj2 (NC_spec BC RBC) k) by lia.
    rewrite (gcode_ext (pb BC) (arr_get BC)) by (intros; apply pb_blc; lia).
    rewrite wrap16_mod. apply Z.mod_mod. lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). apply Hnc. lia.
Qed.

Lemma pro_blk : forall regs m1 m FC,
  CI m1 m (WI FC) -> arr_len FC = tsize t -> GCREGS regs ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x728)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m' s6p_rom)
    /\ HREGS R 0 /\ GI9 m1 m' FC (NC BC)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp LDL RBC RDL.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_9p ()) [] "#>$,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005<S1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf2f1g006IS1Ep,2dsp,1tf0p,2DLp,2HPg007bS1F!t~$p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O9g008@S1Gg008ZS1Hg0098S1IQ1Hf1O2g00:JS1Jp,1tO1O3g00;]S1K!th%2spp,1t!ss$f5O5f2Q!u6D5f4Q!u1/3!u1,Q!u+O<nS1Lg00=IS1Mg00>JS1N!sh$!ww+1!s+1!s%2!sM/!xI&OO1S1PO1S1QO1!s$,S1R!s5/!s9%S!t:7!s/%RO1S1T!sW3U!tk:!sO4V!v`<f5!vY04!vYV;Q!vT$?QS1Wf5O1!s5%@jS1Xg00B1!xG+O2S1Yf6f5!xc$C>S1Zf5g00DBS1[!sH$!uF1!uC%!|'$\O1S1]O1S1^!uJ'_O2S1`Q1_O3O2!ym$D_S1aQ1>!s%$aQ!{q$!t[%E9S1bQ1Ng00F<S1cp,2fxf:g00G=S1dQ1<!vh4!xC5!s%2!~?$eO1S1fO1S1g!tf'h!wC1!s='ig00G`S1jO3S1kf8g00H<S1lO5Q!t^'1Q!tY3!ym51Q!t/;mQ!t&%nf0Q1lO5S1oO3!uu%IGS1p!~C$JgS1qO2S1r!s@%KES1sf9f0f7g00LcS!}1$BCO1O4Q16Q15O1S1uQ!~+$MjS1vg00NJS1wf0g00OQS1x!wB$PaS1yO3S1zQ1G!#4Z$QAS1{f3f1O2S1|Q1{f<f1O2O3!#4Y$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2f3Q1MQ1NQ1SQ1UQ!{6?7!{606!{6ZQ1Wf8!{1$Q1XQ1Yf9f8O3Q1Zf8Q!z3-!sP&9!sP/:f9!sP%9!sP,Q!zV7Q!zQ$!xl+>Q1kf<!x%$Q!x%&Q!wm$Q1sf=f0f;Q!wc0uQ!w2'Q!v|%@!v|/!vw/!vq'!vl+0Q1Wf;!u'/=f<!u'%<!u'/!sD'>f=!sD%=!sD'!uGGBQ1kf@!uG:Af0f?!uGBD!uGO!tw$@f?!tw%@!tw'p,3HLbg00RB!yJ%!yC/O4!t\$Lg00SDS1}Q1qp,1SO2S1~Q1}g00S`S2!yx$g00T=S21O2S22g00UES23!}`'!#8:$24!s6$!#8b1!sB&5O1S26!s2%7O1S28O2S29O2O2S2:!tU%Q!tP$g00UbS2;p,1pO1O2Q1}Q20Q!s7'!u0&2S2<Q!sf'=!u:%VoS2>!sU$2Q!sf2<!uN%O2S2?!sS%WIS2@p,1FQ!uW%!u2$gO1S2AO2!s3$8O1S2B!w~%!sQ52!#4F3!s2/4O1S2CO1S2DO1S2EO1S2FO1S2G!uy%H!#4h'2Q24!t2A1Q!sU01F!#8b$2IO3!sZ+!v;1!}R$O2S2JO2S2KO2S2L!zpGGQ1kfE!zp:Ff0fD!zpBI!zpN2:Q2!xd$2=Q2K!tmGKQ1kfI!tm:Jf0fH!tmBM!tmO!td%LQ2?Q2J!tmGOQ1kfM!tm:Nf0fL!tmBQ!tmO?Q2Jg00XR!#8eHN!#8e/M!#8eTS2MfFO<!|K%YWS2N!tG/fN!t>'Q2MO8!sL%ZbS2OQ1N!sC%Q2MO4!s?%[lS2PQ2M!#Ab&]CS2Q!sO'p!sO'Q1X!uF-fN!vp&Z!su'1!s7,!{g4!#<p$^LS2R!w%$A!sl'0O1g00^eS2SQ1@O1S2TO3O1S2UQ!sQ'fPf1O1Q!s?%!#=B&31x!wX$!|i&!s$'!y7$!v$1O!v$+!w8/N!w8WV!vh$Q!vc%!s~$Q2V!v:%2PQ2V!#:`$!vY%O!vY%V!vY7O!vH+O!vY3O!vY7Q!v+/Q!v+4!v#5!|,GTQ1kfR!|,:Sf0fQ!|,BV!|,O!wZ1Q!wZ8P!#ASU!wW-R!#7N$!sw-Q!xSWW!x?,W!x?/R!x?%W!x?7R!x-+R!x?3R!x?DT!x?H!u\'S!u\4R!u\WX!u\,X!u\/!#3:%X!u\7S!uK+S!u\3S!u\DU!u\D!zsGXQ1kfV!zs:Wf0fU!zsBZ!zsO!w7$U!w74T!zfV!w4'!sn/U!x#WY!wt/V!wt%Y!wt7V!wc+V!wt3V!wtDX!wtF!uF4V!uFWZ!uF/W!uF%Z!uF7W!u5+W!uF3W!uFDY!uFB!z:G\Q1kfZ!z::[f0fY!z:B^!z:O!vy1X!z1V!vv-Z!#6j3Y!{&[!w[1Z!wJ+Z!w[3Z!w[D\!w[D!u6'[!u64Z!u6i[!t}+[!u63[!u6D]!u6@!yiG`Q1kf^!yi:_f0f]!yiBb!yiO!vi$]!vi4\!vii^!vX+^!vi3^!viD`!viB!t;3_!t&+_!t;3_!t;Da!t;>!w|GdQ1kfb!w|:cf0fa!w|Bf!#VGO!un/a!u]+b!un3b!unDd!un@!sk$c!s|3c!s|De!s|<!vjGhQ1kff!vj:gf0fe!vjBj!vjOZfe!uW3f!uWDh!uW>!si$g!siDi!si:!v@GlQ1kfj!v@:kf0fi!v@Bn!v@Qi!uDDl!uD:g00_G!#R]G!#4'+kfj!#4,RfcOG!#Q^$`TS2[Q1NfkQ!#^T'aWS2\p!#r&$2S2]Q2Ig00biS2^Q2^g00cHS2_!#[<$`Q!#rU&g00cgS2aQ1HfjO2O7Q1LQ!t&,Q2]Q24O2S2bQ2IQ!s_-Q!sZ$!u9$O2S2c!s`3!#Dk$!#]61!#\6'DO!#jW22S2d!t1$^!s%$`O1S2eO1S2f!sl$!#rH48O1S2!#l[%O1S2h!s,%i!tg+HPO2S2j!tgB!#mx11Q1f!sz,kO1S2l!tr/m!wq'!tt$_O1Q!t@-D!t@$n!v%K1Q!#_v$oO1S2pO1S2qO1S2r!tL'sO2S2tQ24!w>$FQ19O1S2u!t=+BCO2S2v!t=$g00e9S2w!u\=2Q2k!w61xQ!v{&3O1O5!u&$!sf;2Q!u}1yQ2f!zk$!s^D!vy+2F!uL%z!tS1{!x`'!s%%fO1S2|O1S2}O1S2~O1S30!{n$!t8E!tv%G!t--1O2S31Q!sh$SLO5!se-!|G,f;S32!|G+33Q2BO2S34!uY%MCO5O2!s$3!xO,l!|1$!|%6fk!|]1lQ!|R6c!sH2!{i%f!yk$j!sB2!z99n!sL2!yF'2uQ!y1&!uk&lQ!x_<lQ!x?9lQ2{Q!wE6lQ!vs6lQ!vQ?!#8?FqQ1kfo!#8?9pf0fn!#8?As!#DCN!vO$n!x+<m!x+1o!x+Do!x+>o!x+Ho!x+>o!x+=o!x+:o!x+:o!x+7o!x+B!tr'p!u~Dp!u~>p!u~Hp!u~>p!u~=p!u~:p!u~:p!u~7p!u~>!{&GuQ1kfs!{&:tf0fr!{&Bw!{&Tr!wYDs!wY>s!wYHs!wY>s!wY=s!wY:s!wY:s!wY7s!wY@!tp't!uZ>t!uZHt!uZ>t!uZ=t!uZ:t!uZ:t!uZ7t!uZ<!z3GyQ1kfw!z3:xf0fv!z3B{!z3Tv!w5>w!w5Hw!w5>w!w5=w!w5:w!w5:w!w57w!w5>!tn'x!u<Hx!u<>x!u<=x!u<:x!u<:x!u<7x!u<:!yIG}Q1kf{!yI:|f0fz!yIAp+01@!yLTz!vrH{!vr>{!vr={!vr:{!vr:{!vr7{!vr<!tl'|!tl>|!tl=|!tl:|!tl:|!tl7|!tl8!x^Fp+01BQ1k!w}$!xd9p+01Af0f~!xgED!xgT~!vS=!ta%!vV;!sD&!vY7!sA&!v\7!sA%!v_5!s>&!vb8!sa-A!t]@A!t]=A!t]=A!t]:A!t]6!x?JF!x?&D!x?=Ef0p+01C!xBEH!xBO!u3'C!vG@D!vG=D!vG=D!vG:D!vG8!s_-E!t==E!t==E!t=:E!t=4!w\JJ!w\&H!w\=I!w\%G!w\EL!w\WG!v#=H!v#=H!v#:H!v#6!s]-I!sx=I!sx:I!sx2!vwJN!vw&L!vw=M!vw%K!vwEP!vwWK!ub=L!ub:L!ub4!s[-M!s[:M!s[0!v=JR!v=&P!v==Q!v=%O!v=ET!v=WO!uE:P!uE0g00gF!#d[P!u2$!sp$!#daRp+01IOG!w<0QQ33Q30Q2]!ts/QQ20Q33Q2uO2S35Q30g00hRS36Q1Hp,1t!t~+i241tn0112400030!s#$S37!xM4R!t78RQ!t+$Q37!xILW!xI&U!xI=V!xI%T!xIEY!xIWT!uA8U!uA-!vA$36Q36g00ilS38f0!$K_%}!wr$!#bg,11Q1OO1S39O1S3:!#`;&S3;Q2\f0!$DL$L!$GV&\!$;2%kDS3<Q2IQ1J!sJ%O2!t#-2!#fC02Q2CO1S3=!#aD/!t3$>!t++!#E`&!sw'!s:$!s2$Q2iO!#>X,!$Jp%2MCO2S3?g00kaS3@!s8$g00l=S3Af1!tb'H!sY+f0O2S3BQ3@f0Q1Jf3!sI'!sF&!#jc,f1O3S3CO2Q3@Q3C!uP1!s%8;!uE%!#ji3S3EO1S3FO2O2S3G!xW%i251i!x\$5!y#$HQ1I!#l-,3H!tm'!$TOKp+01\!#|>&f4p+01[!#|?U;!t]0+01\O2Q1Jf5!tZ%!$b++f6!~0+`O5!$b'C!sN$p+01_!tr+7p+01^!trV9!$<u1!t&%!$<x1f8!t<$!t,V8!$6/$p+01a!#iL$!sx&9!t7&!$$4U!$/m+f:!t#&!$/nU2[!tf&c!#k7&2\f;!$OS$!#\_%f;O!#rj&+01bO2O7!s],d!#k/+Q2\f<!$P5&!se-<!#]D&!#3\'e!s[-32f=!s[%BO2!#;Y,!sS+f!sP->!sP$3!t@/!s9$!sV/g!t'1?!t'%u!s^%36Q1Hf?!xV+!#832O!|J&g00mVS3Ig00nYS3Jf@O2!sc&@!sc=3i263Csd!}<$6i274Cdyn!s4$7i283Cmc!s3$8i293CDL!s3$9i2:3CFC!s3$:i2;3HT!s@%;i2<3Ha!$_`$<i2=3Hs!sg%=i2>3HC'!s3$>i2?3HR!#88$?i2@3L!st&@i2A2HB!s2$Ai2B3L!tB&Bi2C3R!s3&Ci2D3H!ti&Di2E3HttpB212Ef0Q38g00odS3K!#8:'3;Q2\Q3K!#7l2!s9$Q!#7h&!sG&O2Q!#767!sf+}!s3'!#7813?Q!#6~%Q3A!ss,!#6z$!#6p+!t5-G!#;8,!#5Z&3H!sJ+!#5NO[!|k'Q3Kp+01Z!#5Of[O2S3L!t_/!#5S+Q3K!#5T'_!#5TI_p+01^!tx2]!#5Ui_!#5U2!t-&^!#5V``!#5V-!sy&_!#5Wa!sm&`!#5X`b!#3\+!yk&S3M!#4u'!za&!#5]&aO2S3N!#5`-cQ20Q3M!#5S0!s\&!#5T/!#61-32!t9+O!#5X;eQ3OQ30Q3M!#5n2Q3O!#51'1SO5g011>S3P!z4$S!#Co%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!~~%!~|$11XS3Q!~|3Q!~|5Q!~|0Q!~|AQ!~|/Q!~|CQ!~|<Q!~|FQ!~|^Qp!~|b!~o&Q!~o5Q!~od!tk$!~o~!t-$!~oqQp!~ohQp!~or!y^$S3R!~9-!{6$!~b6R!~b3Q!~bD!t+&S!~b?S!~b$R!~b5S!~b,UO5Q!~]&U!~]~!~]032S3T!~]3T!~]5T!~]0T!~]AT!~]/T!~]CT!~]<T!~]FT!~]^T!~]jT!~]5T!~]dT!~]~!t-+!~]qT!~]iT!~]s!y^$S3U!~4-T!~]:U!~]3T!~]D!t+&V!~]?V!~]$U!~]5V!~],V!~],V!~]~!~]&!#Ln%103010101p,3Hmcp,3RDLp,3LD!|;$Op+01!wV$Sp+01RftfpflfWfSf6f2f1O?i2F2t0!sz$F!{|'IQ3!$-h$2S3WQ37O3g014LS3X!sE$7Q1H!u~,X!#]<$f0O5i2G1z!ts$Gf1Q3Wf0O6!sO,W!#]e&WO5g014jQ3J!sj'g0165S3Yp+01L!tI$6Q!#`z-XQ3WQ30g017F!tk-Z!#gM1X!wZ$W!$>a%[!sX%8!uE/\!sX;uO2S3]Q2fg019LS3^!$?Y%!sU91FQ1fO1S3_O2S3`Q2fQ3A!sX+!sU8QO1S3aO2S3b!t4%:jS3c!sZ'!#6^-!se+Y!ul%Q!u^4YQ!uS$Q!uE4YQ!u:$Q!u5:YQ!tz=YQ!tg$Q!tb3!#dsI^!#ds%\!#ds<]!#ds$[!#dsD`!#dsV[!vL;\!vL;\!vLA\!vL>\!vL<!sg-]!tG;]!tGA]!tG>]!tG8!wkJb!wk&`!wk=a!wk%_!wkEd!wkW_!v1;`!v1A`!v1>`!v1:!se-a!t+Aa!t+>a!t+6!w5Jf!w5&d!w5=e!w5%c!w5Eh!w5Wc!unAd!un>d!un8!sc-e!sc>e!sc4!vQJj!vQ&h!vQ=i!vQ%g!vQEl!vQWg!uM>h!uM4p,3HspQ!#Gj%_!%HN&3dQ1}!#Dy$29O2S3eO2S3fp,3HttQ!#H{,!sn&2S3gQ!#I#,!s=%!#I$'!sL'!#I%:!sF'!#I&$!sc&2iO2S3hO2S3!s0$jO2g01<H!sE&!sj,1Q1\O1S3kO1S3l!uo,2S3m!tw$!s7&Q1FQ2hO1S3nO2S3o!sv$=!yp&!#_U&!tL+0!u4$4!su-!u#'O2O3g01?4!tX03>Q!$U>+!s7$2!tE,!#qM'!$WF,2!tN$@J!uF1SQ3W!sf&WQ1V!sL&A^!sL1qQ3Z!#rj%ZQ23Q!%?:%:O1S3!x-$q!s_&C2S3r!#@7'!$W}91Q2pO1S3sO1S3t!#s'$u!s,%vQ!#@c$dfyg01DBS3wQ24Q28O2S3xQ3@Q1q!$`Q$3y!th&28!th%1q!yR$!z|+000S3z!sK'!sY${g01DjS3|g01EFS3}!t&%f1O3pB0000i2H2Ha!{M$HS3~Q3{Q3|!si'!t'/12HS40Q1ji2I6__sat1pB212Ii2J!s6%2!s6$JS41Q3|p-0Q1Hg01EjS42g01FJS43O1g01G6S44Q!s3'VS45!%W7%S46g01H4S47Q1H!sE$HRS48g01I6S49!s;'IaS4:g01J@S4;Q4;g01J`S4<g01K@S4=Q!sQ&Q4:Q!sG$Q!sB%dS4>!sB:LHS4?!u#%M3S4@!zh$qO2S4Ag01MVS4Bg01N=S4C!sA$3O2S4DO4g01N`S4EO7S4Fg01O@S4G!t27f3O6S4HO7S4IQ2SQ4;O1Q4FO8g01Od!sX,<O2S4Jg01PFS4Kf0f2Q3PQ1vg01Q8S4LO2S4M!|Y$!s9$Xf0f2O2Q4LO3dg01RD!u0%f1O3S4NO4S4Oi2K4__ff!we$Ki2L8__varmap!s8$Li2M5__wi!#ml$Mi2N4__x1!y&$Ni2O4__p!s4%OS4P!xG%Q1LQ3B!w{%Q!yE%!s3%R!yG-N!s+$OS4Sf0!#4g$!#Mi$vO2S4T!#5N$4Up,!#KA$]O3i2P7__arith!tZ$Pi2Q;liafast_de!t~%QQ!yw-Q42!y`$Q!yh&Q46Q!yT&Q48!wO7Q!y69Q4HQ!y49Q!y/'RcS4V!tB$DQ!y8%3vO2O3S4WQ!y5$SFS4X!sG$!sD$!}8$4YQ10Q27O!wW$ZO4Q!yC%[O7S4\!xx,!tI>Q!t-$Q!t%&YQ1<O3S4]!sq&O8Q4JQ4O!xL%!x@%!x7%!x/%!x#%!w|+f1!wP%f0!wN&^!%L'&4_!s@&1!s@&`!#5N,;O!xL$a!~o0!xN&f0Q1~!x4-!x%%!wr%O:Q1LQ!%L{$4Tg01SiS4bQ3JO1O2!s>%g01TnS4c!s;$p,1S!#7C%v!}7&dO2!sQ'!si%V3S4e!si0Q20Q!s9&!#6y,!%`v&2S4f!s~&!ss%O2Q!#7Y-1!%QY$!#7-%ep+01`!yzz!xT@!#3{$_O2S4g!x_$D!yD+hQ!#3A$i!yGJA!zO%W;S4j!zp'gO3S4k!yLY!~@$_f0O2S4l!~G%m!#8s%1[f1!u+&n!y4:3e!%gu%3HspO3S4o!y9/S4p!~0~!~0=!v3$BQ!}J-qO7S4r!w%J!~h%k!vv&s!sq$!}J_f0!#5g%tO2S4u!{<'n!vz&vQ!}3<3d!v}2w!}8;20!%Z+%2S4xQ!}>2Q!}9&Q1`!#DV%_!}8&y!}8/xQ!}334f!sY%!sN%!#ES%!#H6${p+024Q1dQ15Q2B!%dG$4zO2g01W^S4{Q2tO1S4|!#I;%!s\61FQ1]O1S4}!sd&~O2Q4{Q2]O1S50!s_=3l!sW%51!sW$!#`C$1O3!tj94!sS&2!t+%1`O1S53O!%0%Jp+027!#K`$25!#K`;26f0!tD&!#K`A29!#K`Jp+01n!uJ06Q4zO2Q!vs77Q!v]$!vU77Q!vG@7Q!v9$!v1,!sd18!t#=8!t#A8!t#/!w0J;!w0&9!w0=:!w0%8!w0E=!#OjM!u//:!ui=;!uiA;!ui1!sb1<!sbA<!sb,!vKJ?!vK&=!vK=>!vK%<!vKEA!vKZ>!uLA?!uL,p,3Hcfg01Xb!#pa$3mem!#lW$!%1T/!%tU%_!$\x$3fQ1!%c?'!%h@%S5!%=C$Z!sj%!s=,!#X1$!%ew&!#5E%!#6B%!%es%56!sG'<!sG0!tS+!sL%7O2S58O2S59O2S5:!wYJD!wY&B!wY=C!wY%A!wYEF!wYN3fQ5:Q1LQ54Q59!t|JH!t|&F!t|=G!t|%E!t|EJ!t|N!ts&LQ55Q58!t|JL!t|&J!t|=K!t|%I!t|EN!t|O!ts%LQ56Q57!t|JP!t|&N!t|=O!t|%M!t|ER!t|O6Q57g01Z4S5;g01ZUS5<g01[]S5=!#G?%Og01\cS5>p+02Qg01]g!#Lx$^DS5?!$S]$SQ!s0$Q2]!s/&1`!s/&!#[['!s>&q!s/%!#~U$!s:1!s/942Q1HO1O3!s$5S5@g01^dS5AO3S5Bg01_kS5Cp!$Vk$2!%ck,!#yE+O6g01a9S5DO4S5EO3S5Fg01b=S5Gg01cES5H!%4;0!s%^30O1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aQ2sQ2`g01dMS5!#sU%eUS5cQ1qO1O2S5dO4S5eQ5?Q5<Q5GQ5a!#MQ&1Q!%9y'5fQ2`Q!sg$Q5c!#`,'1S5gO2S5hO4S5i!sj7!sm%qO1S5j!sr'k!sr024!tV%lO4S5m!tV9!sb,n!tV4!%wx'5o!so%pO4S5q!so33uO1S5r!tI1I!sX%sO4S5t!tI9!#`4$O1S5u!tI44O1S5v!sj%wO4S5x!uy<3sO1S5y!sr'z!sr4!xr${!sr%|O4S5}!v%:!sj+~!sj325O1S60!sj$61O4S62!sj%g01f]g01geS63Q!y'%!sw+!s%+2oO1S64O1S6!so$6!t7&67O3S68Q63Q!{~+!yt$69O1S6:O1S6;!sv$eO1S6<Q2AO3S6=O2S6>!v/:!s%$!t:%?O1S6@!t:'A!wg1BO1S6BO2S6CO4S6D!v29!se,E!vv4\O1S6F!v2%GO4S6H!wj<!tY%I!sr'J!sr06<!sj%KO4S6L!tV:!sb+M!wb4CO1S6N!sj%OO4S6P!v9<!wE%!#W\%S6R!uJ4PO1S6S!sr%TO4S6U!t^:!sj+V!sj33!x&$W!sj%XO4S6Y!t^9!xu,Z!tV42!z1&[O1S6\!sr%]O4S6^!z6+hkQ1yg01j!yS-2^Q!yL%_O1S6!y`$aO1S6bQ!#4E&4S6cQ42Q5<O1O3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lO3S6mO3S6nO3S6oO3S6pO3S6qO3S6rO3S6sg01jeS6tp+02OQ2tQ2up,2BCQ1qQ2tp!$|F$jQ3|!#W#2g01lAS6u!#U`%!#W1&!#[$VAQ4BQ4A!#U|%!sSCg01l_S6v!#b,&uO2S6w!#Va&7!#Va:Q1!#o$&1qO2S6!#mZ'!sf$yO2S6zf!$1F$Pi2R7!#e6%!s7$RS6{p,3R!v5%6{O2!#Z9$!#Z6B!#XxE!#db&2sO2O3S6|g01mFS6}!sG&!s7%mS6~!sU$YQ4AO3O3!vJ+!#YF>Q1HQ1G!t+$0f0!t1$S70Q20Q7!#sk&1qO2!#AS%12Nf0p,1SO1!#Xw2aQ44!%||$71Q7!#rk$GQ1?Q71O1S72g01nPS73!#AW%PQ4|Q2`O4g01oPQ71f0O2S74!#LL%Hg0202S75f0O1Q!#@++O!#@+6Q2fQ1qO8O3O2i2S2bs!uR$SO2eQ1aQ!t^/72Q!tQ/{Q20g020oS76Q!#C3$RQ5B!t?CO6Q5DO4S77Q5aO2S78!wb%1!uH$Q!u<,Q!u7&76Q77Q5dO2O3!#Dz%!tl$!#D^+Q5EQ5eO4eQ5;Q5<Q5FQ5iQ6rQ!},7!#z:%!#m'%5fO2S79!}>>Q!}9n!#eA$!#yc&S7:!}IH7:Q6vQ!}9Q!t2,;!}>$!ul'uO2O2!}='!}2&7<!}2'!sL&7<!}7v5fO2O3Q!}/-Q!}&+7:O3S7=!},Y5fO2!}&1!us,>!}2G!{J@79!zX=!|iG!tZ&8!zz1!|hEQ78!vQ%!{~Ch!{~Bi!{~1mQ6q!{~724!{y+kO2S7?!{y~!{y/Y!#:4HY!{iN3{Q3@!uG$!{T8@!{T&24Q7@!{Owk!{O=4YO3S7A!{OZk!{O224O2S7B!{Je?!{J`24!{EZk!{EFl!{EBm!{E1qQ6p!{E75o!{E+nO2S7C!#8@~!#8@25oO2S7D!#8;HD!#8;S5o!$0f$5o!{X:E!{X&5oQ7E!{Xwn!#8%=DO3S7F!{XZn!{X2!vh%G!{XeC!{X`5o!{XZn!{XFp!{XBq!{X1tQ6o!#7w7I!{X+rO2S7H!{X~!{X42IO2S7I!{XII!{XT2I!{X%2I!{X:J!#82&IQ7J!{Xwr!{X>IO3S7K!{XZr!#822!vh$L!{XeH!#82`I!{XZr!{XFs!{XBt!{X1xQ6n!#827v!{X+uO2S7M!#82~!#823vO2S7N!{XIN!#82Tv!#82%v!{X:O!#82&vQ7O!{Xwu!{X>NO3S7P!{XZu!#822!vh$Q!{XeM!#82`v!{XZu!{XFw!{XBx!{X1}Q6m!{X8{!{X+zO2S7R!{X~!{X5{O2S7S!{XIS!{XU{!{X&{!{X:T!{X'{Q7T!{Xwz!{X>SO3S7U!{XZz!{X3!vh$V!{XeR!{Xa{!{XZz!{XF|!{XB}!{X062Q6l!{X76!$oH'5~O2S7W!{X~!{X460O2S7X!{XIX!{XT60!{X%60!{X:Y!{X&60Q7Y!{Xw~!{X>XO3S7Z!{XZ~!{X2!vh%[!{XeW!{X`60!{XZ~!{XE61!{XA62!{X1>Q6k!x@,!xC5g0223S7\!sA$5Q1Hf2O2S7]f!{N+O4S7^!xg,!$EK7g022QS7_!{oV!$O4$!$Hf$!$VL$2!#_N'`!$D~$7a!|&I`!$JF/O7S7b!$F='!tjX!{-167O2O3S7c!t5$!sB$7a!sB'<O2S7dO3S7e!t{H!sf22AO2S7fO3Q4BQ6|!u9+!$GbBi2T4__x!x}%T!xQ&!$E_%^Q4nO2Q1}f1f0O!xE$g!$Fy'f1!uF$S7hQ20Q1[f2!$G0$7i!uB&jO!&x1&7i!tm$!s[%!#nL$k!$0V$!$HM1Tf0!$9-'f3!$RY0!$HB+76Q5E!#kk%l!tS$!s<,6;O2S7m!tQ$!tN,m!tN'Q7l!#lD$2!{_6>!{_1DQ6j!#Qw7B!#89&6!w:$n!#Qw~!#Qw3BO2S7o!{5Io!#QwTB!#Qw%B!#899p!#Qw&BQ7p!#89u6A!#89=oO3S7q!#89X6A!#Qw2!vh$r!#89dn!#Qw`B!#89X!vG$!#89BC!#89AD!{X1HQ6i!#@k7!'$K'6EO2S7s!#@k~!#@k3FO2S7t!{XIt!#@kTF!#@k%F!{X:u!#@k&FQ7u!{XwE!{X>tO3S7v!{XZE!#@k2!vh$w!{Xes!#@k`F!{XZE!{XFG!{XBH!{X1LQ6h!{X8<!{X+JO2S7x!{X~!{X-7d!{MId!{MU<!{M&<!{M:y!{M'<Q7y!{MwJ!{M>dO3S7z!{MZJ!{M3<O2S7{!{Mex!{Ma<!{MZJ!{MFK!{MBL!{M1PQ6g!{M8N!{M+MO2S7|!#8#~!#8#3NO2S7}!{XI}!{XUN!{X&N!{X:~!{X'NQ7~!{XwM!{X>}O3S80!{XZM!{X3NO2S81!{Xe|!{XaN!{XZM!{XFO!{XBP!{X1UQ6f!{X8S!{X+RO2S82!{X~!{X5SO2S83!{XH83!{XUS!{X&S!{X984!{X'SQ84!{XwR!{X=83O3S85!{XZR!{X3!vh$6!{Xd82!{XaS!{XZR!{XFT!{XBU!{X1YQ6e!{X8W!{X+VO2S87!{X~!{X5WO2S88!{XI8!{XUW!{X&W!{X:9!{X'WQ89!{XwV!{X>8O3S8:!{XZV!{X3!vh$;!{Xe7!{XaW!{XZV!{XFX!{XBY!{X1^Q6d!{X8\!{X+ZO2S8<!{X~!{X5\O2S8=!{XI=!{XU\!{X&\!{X:>!{X'\Q8>!{XwZ!{X>=O3S8?!{XZZ!{X3!vh$@!{Xe<!{Xa\!{XZZ!{XF]!{XB^!{X1!$Zl'!xE&4PQ4Sf0!%lL,p!%H^%!%j+$,3Hmc!#du0S8AQ1}!#dr&!$i6&!#dl&b!#dG7cO4eg0235!tV%O2O6!s$Cg023VS8B!sn/!$^W%eQ6sO3O4S8CeQ8Cg024]!s?$!tC'PQ77O3!sU&6c!s/'!$^L%Q!$_I'!$`>'!$a;'!$b0'!$b}'!$cr'!$dr'!$fL&Q!$gA+!$h>'!$i3'!$in'!$jh'!$k]'e!wJ'!$pW6!s$1S8Df0O4Q!u}+PQ77Q8DO4S8EeQ8Eg025kS8!%fF$!$}S&SQ4zO2S8G!%,I7SQ4~O2S8HQ50O3S8I!sG551O2S8J!$~\-S8K!sN62O2S8LQ5!ty$MQ3|O2S8NO2S8OO2fLQ8FQ8IQ8OfH!s1$KQ8NfD!s1$MQ3|fCQ1jO4!s$%!t+,8GQ4{Q!$Y1'S!$Y10Pp!$Y1=8Pg026FS8QQ5aQ5cQ2sO!uB$RO2O1!v&/8H!t3&8PQ5HQ69O1S8S!sL4J!sL,!{A$!sD1L!sD-;!sD&3|!#m3$O2S8TeQ8Teg027NQ8P!uC&?g028VS8U!$\~$96S8VO2S8Wg02:>S8XQ1HQ8VQ2BQ8RO4Q5?Q8WQ!s=+4}Q8S!s=53lQ6b!s=524Q6;O4Q42Q8W!z0,S8YO3S8ZeQ8ZQ8F!uI$~!~c$1!'2B:!s%~!s%B3E!$ip$!s${S8[O1S8\O2S8]!%1v%!#o5']O2S8^Q3@Q2]Q!sJ%_O2S8`!sM01`O2S8aQ3@Q1`!sM&bO2S8c!sM0!%Y^,8dQ3@!%Y^/!uf&!$rd$]!tk,eO1S8fO2S8gO2S8h!sx&!$gm'!sa%8e!sT%iO2S8jO2S8k!sO&!%}R,!sD%lO2S8m!sj$z!ss33FO2S8nO2S8oQ1LQ!s++!~9%pO2S8qO2S8rO2S8sO2S8tO2S8uO2S8vO2S8wO2!yh$~Q8]!#9[1!%P%'2?!#w@1!sN$!%D]\!%N5JDQ!$l''!wj%x!#Ao&!%CfN4_Q3@f1!si$!%MS@!u^3O4Q8FQ8`Q8w!s/$^Q8_!ur+!s%%Q!#|-$1HQ5?Q43g02:^S8yg02;JS8z!#3:$<3S8{Q1HQ2eO2S8|Q!s?$Q!s:&!&q|$O2S8}!s9'!zq$~O3S90O3g02<\S91O2!w2'O3!w4+!$&e$7]f1!$&j%3O2S92O4S93!wND!#FxV!wT$3;O2S94Q4BQ7`!#D&'!%Yn85O6O7!x_,!tYn!%Nc$!$+0$!%$\%2S95!t^B6O6S9!ta^F!t#;7O6S97!t#/!#JaE!#H:&7`O3S9!#S>&O8O8!{JHTi2U4__x3!s4$U!{^%i2V4__p!#E;$Vi2W4__p!sH%W!zw6!#5E$3;f1O2f!%AG&}Q1_f3O2f5!s7,qf2O2f7!%Kc%qQ20f3f4O2S9!%d31!$'m4!s+$U!}$%!s+$V!s+$Wf0Q4UQ3eQ3j!%=u%!%jw%p,1SfYfZ!}L%9!#4+7!uB7!}>&Q8y!|s1fO2S9:Q!}H'=HS9;!s1%>1S9<!sJ$IO2Q8|O3Q90O3O3Q!}%A!$4n,4O2f2!$4k,9=f1Q92O4!}8Z96!{wY!$2?$`!#N^%7I!|''7O2S9>O3S9?!$2M$!}|&>O2S9@!|>+!tAV7:Q4BQ9>!sj'97O!s$$!|k[!|h98O6!tUA95!uL$Z!#S^+!tNp9O6Q4[!~8K98Q6vQ!#:J,!~&K!}z%i2X4__x4!s4$X!#:h%!~$$!}x%i2Y4__p!sF%Y!{m<1Lf!#Hr$!%b1&<Q2I!#8l$A!%tS7!~L'!$5]$Lf7Q1}f3!%b{%Q1Lf9!sr&2Q3vO2!s?'3@Q99!#<J0!~`CX!~f5!s+$Yf0Q1~Q3dQ3hQ3g!%tX'!~x?;!#=F5cQ8v!s/$aQ8bQ!%]td!%]$Jk!xf2!#@2NuQ3@Q4n!#@39Q!%\A1!u^%hQ8u!s/$dQ8g!u[c!#>J\lO2!$A</Q4H!|9/F!%cqU3lf0O2f1O2Q!%o76f0Q3o!#H['fX!#Etp!v$:!%cSH!v1%nO2!#495!#FjKf!se,!%cOX!tO$2!#Fu%f!#Fu93m!va<!yw&kQ8tQ8FQ6xQ8jg02>Z!t5$}g02?H!s1+@=O3Q1qO4S9BQ3Pg02@bg02AHO2S9C!sq&mQ8sQ8FQ3?Q8lQ8A!#=[-Q!#=U<g02An!s-%BW!s-%C8Q17O1O2Q9:O3!#=|&!#Gz1`O2!s7&9;!s+$!#=x$BO2S9DQ8}O3!s?'DQ8~!#Z_+!#>2F92f4!#>'+f1Q9=!#>$E!#9$?>!#e5,!$|P'!#=R$4O2S9EO3Q7!#mo,!#Gtu!#ID$!#Gd,!#?g[95Q!#?N&!#?C+96!#=,]97!|KG9E!}&_i!}&-!#=GP!#=?5!#<}5GQ1Hf2Q!&0C&!#H7$!&0<+!#HT+!%f[&!#<Z%!#=D'f5!#=0+3@f!s6'3@f3!u4$!#<mXf0Q3?Q3i!#X%,!&2>'!#<_'2MCfWfY!#h+%9!#3046zQ8r!#30%6yQ9BQ!~W+oQ8q!#3J&n!s@'S9F!sC'pQ!s2+3|Q9F!#bA,!s$/Q!#Z6,g02CVS9G!#bO%T!#bO0Q!#bO>9HQ5`O2S9!$vv%9IQ8\!vv&!t-+Q9GQ9HQ69O2S9J!sO&J!sO>:O2S9K!sO&K!sO>_O2S9L!sO&L!#87$!sO8!tr$M!sO&M!z\%!sO8aO2S9!$4g%9N!sO=2^Q6aO1S9OO2S9P!sW&P!#sZ%!sW99OO1S9QO2S9R!sW&RQ!'%M$!sW:QO1S9SO2S9T!sW&T!sWASO1S9UO2S9V!sW&V!sW'!#eo+!s$/S9WeQ9Weg02DZQ9HQ5?Q8Ug02EcS9XQ1HO2S9YQ8XQ!s4$Q5`Q8\O4S9ZQ5?Q!s@/69!s@&[!s@4:!s@&\!s@4_Q8fO4S9]!s@4`Q8iO4S9^!s@4a!s@&_!s@39OQ2uO4S9`!s@4QQ3FO4S9a!s@4S!s@&b!s@4U!s@&cQ42Q9YO1S9dO!#nc69eO2S9feQ9fQ8FQ!#BT'1q!|U-S!#uu8_f0O8S9g!wt&g!wt&S9hpB!'yN$L!swQ!#^<$!s|%i!s|&i!s|+j!s|%S9k!t#T`!sz%l!sz&l!&ci%S9m!sz'n!szTe!sz%!%3m%9oQ1FQ3DO1S9p!t&%q!t&'r!t&Tf!t&%s!t&&s!uz+t!sz'u!szT|!sz%!$|a%9!$|a&!sw'w!swT}!sw%x!sw&x!ts+y!sz'z!#hI$9{O2S9!s0$}O2S9~O2S:0O2!#CJ$FBS:1!t5$f0O2Q9hepB0123Q8FQ9kQ:0Q1HQ:1!tR$!sH%j!sH/nQ9~!so%GZ!tq$!sJ%m!sJ/rQ9}!sJ%Ha!u8$!sJ%q!sJ/uQ9|!t8+BC!sH%t!sH/wQ9{!sl%J9!v9@f0O7!s^-z!$&b%:1g02KU!#H4%!t-$y!t-'!#;/2!wS2g02LhS:2!#;+%V!#;+0!tS8!#;+&:3!}_%3S:4!wp%:4!wp&!}\9:2Q:3!}B-3S:5!s_&5!s_G`!sZ%6!sZ&6!|z&!sZ@e!sZ%7!sZ&7Q!|R%!sZ@f!sZ%!&Ge%:8!tjG|!sZ%9!sZ&9!{j0!sZ:}!sZ%:!sZ&:!t61!#:82S:;eQ:;eg02Mm!wu&U!wu1R!wu>!#7o22_Q3F!s=6!'`<%!sB8`Q2i!s=6eQ9p!s=6f!sk9|Q2u!s=6}!sT%!#9C32S:<eQ:<Q8Fg02O6S:!$'V&TQ:3Q8Xg02P>S:>Q1vQ68Q1yO4S:?O4S:@Q1LQ!sU3Q!sP&=!sP&AO4S:B!sP?3Q6;Q6<Q6SO3S:CQ4LO4S:!{h$E!s^ESQ6\O3S:F!s^&GO4S:H!s^E\Q2uO3S:I!s^&JO4S:K!s^D2uQ4}O3S:L!s^&MO4S:N!s^D4}Q3_O3S:O!s^&PO4S:Q!s^D3_Q1FQ3=O1S:RO3S:S!sf&TO4S:U!sfD:RQ3aO3S:V!s^&WO4S:X!tFE!%rU$:O1S:YO3S:Z!sf&[O4S:\!tFEY!#{i%6[O1O1S:]O3S:^!sk&_O4S:`!skE]!sk&!+m@%:!u@$b!sk&cO4S:d!skEaQ3pO3S:e!s^&fO4S:g!uxE!+|l&!+54$S:hO3S:i!sk&jO4S:k!tKEh!sk$^O1S:lO3S:m!sf&nO4S:o!sfEl!tS&3k!tS%!u@$q!sk&rO4S:s!skEp!%s[$:t!s^&uO4S:v!#=y$:wO2S:xO2S:yO2S:zO2S:{O2S:!sD$}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6!$#g%}Q1qQ2tO!$w&%!$Bm$7O2Q4a!$?|&!#`b\I!#w;N!${S+!#fAO!&SM%Q7k!#_W9!$&-+A!$&-~!$&-;!%#,%!&FcW!&Pk$7hQ!&PQD!uT3!#@h%!xN%0Q76Q:3!$|{$;7!$|J%!xa%Q;7!x`,O2eg02QDS;8Q:3Q68O2eQ1vp-0g02RIS;9!zh&:?O3g02RfS;:!{1-g02SjS;;!sL-S;<O4Q!sv%;<O2n01!'J8$20101eQ:@eQ8FQ:BQ;6!zQ-0Q1`!$gJ$;=O2S;!&HX,2A!t|&S;?!x3ci!#~vUk!$j$$;!#_M&S;A!xDQm!u[,4n!u[&BO2S;C!#nC6!&O]0;D!#pg~!#pg-!uc+!%-+%!{%+S;E!#puR!&NU'!x&-F!#q$F!{&56;O2S;G!vU&HO2S;I!{0'G!t-/JO2e!z6&6=!{-+Q!{%,AO3Q!z|0Q!zw,AO3S;K!zw,K!zw6B!zw%EQ;5!zw$LQ!zd/6SO2S;L!|e&!u?&!#Am$2S;!&bk'2TGS;N!tS+4{Q;=O1S;O!$KY$4LO3S;P!$P0J!#hhPhQ4qO7S;Q!y$,!sP9;A!yBJ83O3S;R!#5H0!#5JCQ!#J'$4lQ4tO2S;S!vj$C!yL,!vR%T!vj&!yN/!%3P'3HspO2S;U!yW/Q8FQ;MQ;P!$VTJ!#7o?dQ4BQ8!$S<BQ;M!$UC0g02UGS;V!xR+;=Q2`Q!~#~!~#7;@!%ll$;W!#:,]!~#';B!'7u$!#:58!}|2S;X!wE%g02VVS;Yg02WAS;Z!#Ms'2`O2S;[!~H$!%xx&4O2S;\g02W[S;]!#M+%;Zg02X@S;^!#u[$X`S;_!sm+!sb'!'8;%!%w,';`Q2`Q24!s?&!t%%aO<S;b!y$b:!vj$!%sJ&S;c!y'=\!y''O4!y,%S;dQ1=!~v&;=g02YBS;eQ1<f0O2S;fO2S;gQ3@Q;f!w:$=Q;!+U8%;hO2S;!#UC$+02Ef1g02YlS;j!su+Q!sp%!uu$kO2S;l!sp$kQ;iO2S;mO2S;n!|u$!s?'!t1%!v;%oO2O2S;pg02ZSS;qQ;lQ;m!sR31Hf0!#YL%24O1S;rO2S;sO2g02[<S;tQ;lO1Q;]!wU$HQ3@!sY/!s4$!xC$tQ3@!%?a%1i2Z1y!sH$Z!sN%S;u!u,$k!x+&!uD%vQ;iQ;sg02[ZS;w!sp&!s%/20!t;/!s192!#s4&!t%$g02\!tb&g02\cQ20!td&4O2i2[1m!s]$[i2\1n!s1$\S;x!w2$=!tk'=O2Q;hQ;rg02]GS;y!zw&!u`&^Q;^!tZ:9X!sj'^f0O!&K<&3S;z!z{&!zp%{OBS;|O<O6f0O4Q;pQ3xQ3zQ3~Q40Q!&{K$3pO2S;}Q!&{@'3p!#YI$1qQ3q!#tb0S;!&z[&!&{'$3p!&{'+!tP$HS<0!&z}/!sh0!sF$1!uU&!|Z3!%J+C!#{5W;@Q!$F?0!}X@`Q6vQ;W!#zB5!#|XVk!tIT4s!tI+S<2!#{#HS<3!yJ'L!#?6&[f0!%HF$<!%/`%<5f1!xD$f1Q20Q<5!}q%<6!#?T,4nf!#zK%2Q4v!~2$<7!#zD4S<8f0!#37%7O2p,2spf5O3S<!#yk%i2]7!'$:$!#4r$]i2^!s7&!$fd$^i2_!s7&!'$]$_i2`!s7&!#K\$`i2a3Hx!sf%aO2i2b2Hx!uf$b!{P%O8!#yh,!#CY-6SO2S<:!#B#,!#At&Q!#Ao1HO1g02]lS<;Q1[Q6S!%J>$1!#A~%O2O2e!#Cx1:CO4!#DH4D!#DH=DO3S<!#LA+<!#LA6E!#DH$HQ;4!#DH%!|J%;LO2S<=!#DS,\O2S<>!#DS1S!s>&?!u]9LO1S<@!#DN,<A!#DN`!#D/D!#M3E;R!#;M&<B!#D\J=O3S<C!#D\U!#DQ$!vs&TO2S<D!#D\,!v[$E!#D\5Q!#DM4<?Q<A!#DMf83Q4BQ!$sY,!#>H9<?!#DM0Q!#DH-LQ2`!#R1l<B!#QNR<D!#Q8D<F!#F7~!#F74R!#F7$<G!#F7fT!#F7N<HQ!#C'/LQ;fO2S<I!#Bt,LQ;hO2S<J!#Bl,Q!#Bg+L!#@?$<K!#Ap%<JO2S<!~e$MQ1LQ!s?+!sr%!#7j$N!#7Q$OQ;qQ<KQ<!sM4;rO2S<PO2Q;tQ<K!#BC?!#Av';vQ<JQ<PQ!#Af^;x!tN$L!#@;&L!#A#&Q;{OBS<Q!#@%'<O!#@%/;}Q;~Q<0Q!#>m~!#>m6R!#=JS<G!#>m4!#=RLRQ!#=R1<!%4v%<S!#=H0S!x\&TO2O2Q!#=/8UQ<!$7_-]!s+$^!s+$_!s+$`!s+$a!#D]%!#<96!#5{$<:!#`~+G!#5x%V!#9m,!#9b9<:O1Q!#<<%\!u=$!#<<@F!#<<6G!#<<=GO3S<W!#<<+W!#<<5H!#<<$KQ;3!#<</<>O2S<X!#<<+2uO2S<Y!#<<1!%&a$S<Z!uX9>O1S<[!#<<-\!#<<~!#<<I<C!#<<']!#<<I6wO3S<^!#<<a<EO2S<_!#<<+!v[%`!#<<IZQ<\!#<<g=Q4B!%0B+!#<<<Z!#<<<<>!#<<p]!#<<S_!#<<Ea!#<<~!#<<3<C!#<<%b!#<<e<E!#<<Oc!#<</<>!#<<%d!#<<+<>!#<<%e!#<<7<>!#<<%f!#<<&eO2S<gO2S<hQ1LQ!s?+!sr%!#6^$!$97$<jQ;qQ<fQ<g!sM3!#<<$k!#<<%f!#<<LeQ<k!#<<b<>Q<>!#<<%<>!#<<1l!#<<+j!#<<~!#<<K!#H{$!#<<Pb!#<<^mQ!#<<5\O2S<n!#<<0n!x\&o!#<<=p!#<<kV!#<<-!#5x$q!#<<-!#9b9V!#<<'2u!u=$!#<<@I!#<<6J!#<<=JO3S<r!#<<+r!#<<5K!#<<$NQ;2!#<<0YO2S<s!#<<+4}O2S<t!#<<0!$/v$2S<u!uX9YO1S<v!#<<-w!#<<~!#<<J^!#<<'x!#<<I!$V_$!ub%yO3S<z!#<Gb`O2S<{!#<G+!t&%|!#<GIuQ<w!#<Gf6w!v/$y!#<GCu!#<G=Y!#<Gpx!#<GS{!#<GE}!#<G~!#<G4^!#<G%~!#<Gf`!#<GN=0!#<G0Y!#<G$=1!#<G,Y!#<G$=2!#<G8Y!#<G$=!#;&$kQ=2O2S=4O2S=5Q1LQ!s?+!sr%2!s@$6O!sL$7Q;qQ=3Q=4!sM3;rO2S=8!#<G$=3!#<GK=2Q=8!#<GcYQ<Y!#<G&Y!#<G0=9!#<G'=7!#<G~!#<GL^!#<GT~!#<G]=:Q!#<G42uO2S=;!#<G/=;!x\&<!#<G<==!#<Gkq!#<G-4}O2S=!#dL-!#9m:q!#<G'4}!$JI$!#<G?L!#<G6M!#<G=MO3S=?!#<G'=?!#<G5N!#<G$QQ;1!#<G0tO2S=@!#<G+3_O2S=A!#<G0!$D_$2S=B!uX9tO1S=C!#<G,=D!#<G~!#<GJz!#<G&=E!#<GO!ub%FO3S=G!#<Gb|O2S=H!#<G+!t&%I!#<GH=BQ=D!#<Gf<yQ4BQ=F!#<GB=B!#<G=t!#<Go=!$6fQmQ=H!#<GD=J!#<G~!#<G4z!#<G$=K!#<Gf|!#<GOL!#<G0t!#<G%M!#<G,t!#<G%N!#<G8t!#<G%O!#<G&NO2S=PO2S=QQ1LQ!s?+!sr%!#6i$R!#<G$SQ;qQ=OQ=P!sM3!#<G$T!#<G%O!#<GLNQ=T!#<GctQ<t!#<G&t!#<G1U!#<G+S!#<G~!#<GLz!#<GS=K!#<G^VQ!#<G4!#:g$W!#<G0W!x\&X!#<G=Y!#<Gj=>!#<G-!#5x$Z!#9x,!#9m9=>!#<G'3_!u=$!#<G@O!#<G6P!#<G=PO3S=[!#<G+[!#<G5Q!#<G$UQ;0!#<G/=AO2S=\!#<G+:RO2S=]!#<G03_!s>&^!uX9AO1S=_!#<G-`!#<G~!#<GI=!#nB&S=a!#<GO!ub%bO3S=c!#<Ga=IO2S=d!#<G+!t&%e!#<GI^Q=`!#<Gf=F!v/$b!#<GC^!#<G<=A!#<Gpa!#<GSd!#<GEf!#<G~!#<G3=G!#<G%g!#<Ge=I!#<GOh!#<G/=A!#<G%i!#<G+=A!#<G%j!#<G7=A!#<G%k!#<G&jO2S=lO2S=mQ1LQ!s?+!sr%!#6i$n!#<G$oQ;qQ=kQ=l!sM3!#<G$p!#<G%k!#<GLjQ=p!#<Gb=AQ=A!#<G%=A!#<G1q!#<G+o!#<G~!#<GK!#I-$!#<GPg!#<G^rQ!#<G4!#:g$s!#<G0s!x\&t!#<G=u!#<GkZ!#<G-!#5x$v!#<G-!#9m9Z!#<G':R!u=$!#<G@S!#<G6T!#<G=TO3S=w!#<G+w!#<G5U!#<G$XQ:~!#<G0]O2S=x!#<G+3aO2S=y!#<G0!$n%$2S=z!uX9]O1S={!#<G-|!#<G~!#<GJc!#<G'}!#QhP!ub$~O3S>0!#<GbeO2S>1!#<G+!t&$>2!#<GIzQ=|!#<Ggb!v/$~!#<GCz!#<G=]!#<Gp}!#<GR>1!#<GD>3!#<G~!#<G4c!#<G$>4!#<Gfe!#<GN>5!#<G0]!#<G$>6!#<G,]!#<G$>7!#<G8]!#<G$>8!#;_%>7O2S>9O2S>:Q1LQ!s?+!sr%24O2S>;O2O2S><Q;qQ>8Q>9!sM3;rO2S>=!#<G$>8!#<GK>7Q>=!#<Gc]Q=]!#<G&]!#<G0>>!#<G'><!#<G~!#<GLc!#<GS>4!#<G]>?Q!#<G4:RO2S>@!#<G/>@!x\&A!#<G<>B!#<Gkv!#Qh/aO2S>C!#<G-!#9m9v!#Qh+a!u=$!#<G@V!#<G6W!#<G=WO3S>D!#<G'>D!#<G5X!#<G$\Q:}!#<G0yO2S>E!#<G+:YO2S>F!#Qh1a!s>&G!uX9yO1S>H!#<G,>I!#<G~!#<GI>0!#<G&>J!#QhP!ub$KO3S>L!#<Ga>2O2S>M!#<G+!t&%N!#<GH>GQ>I!#<Gg~!v/$K!#<GB>G!#<G=y!#<Go>J!#<GSM!#<GEO!#<G~!#<G3>0!#<G%P!#<Ge>2!#<GOQ!#<G0y!#<G%R!#<G,y!#<G%S!#<G8y!#<G%T!#<G&SO2S>UO2S>VQ1LQ!s?+!sr%!#6i$W!#<G$XQ;qQ>TQ>U!sM3!#<G$Y!#<G%T!#<GLSQ>Y!#<GcyQ=y!#<G&y!#<G1Z!#<G+X!#<G~!#<GK!#I-$!#<GPP!#<G^[Q!#<G4!#:g$\!#<G0\!x\&]!#<G=^!#<Gj>C!#Qh/YO2S>_!#9x,!#9m9>C!#Qh+Y!u=$!#<G@Z!#<G6[!#<G=[O3S>`!#<G+`!#<G5\!#<G$`Q:|!#<G/>FO2S>a!#<G,]O2S>b!#Qh1Y!s>&c!uX9FO1S>d!#<G-e!#<G~!#<GJL!#<G'f!#<GP!ub$gO3S>h!#<GbNO2S>i!#<G,!t&$j!#<GIcQ>e!#<Gf>K!v/$g!#<GCc!#<G<>F!#<Gpf!#<GSi!#<GEk!#<G~!#<G4L!#<G%l!#<GfN!#<GOm!#<G/>F!#<G%n!#<G+>F!#<G%o!#<G7>F!#<G%p!#<G&oO2S>qO2S>rQ1LQ!s?+!sr%!#6i$s!#<G$tQ;qQ>pQ>q!sM3!#<G$u!#<G%p!#<GLoQ>u!#<Gb>FQ>F!#<G%>F!#<G1v!#<G+t!#<G~!#<GLL!#<GTl!#<G^!v{+!#Qh-YO2S>x!#<G0x!x\&y!#<G=z!#<Gk_!#<G/]O2S>{!#<G-!#9m9_!#<G+]!u=$!#<G@^!#<G6_!#<G=_O3S>|!#<G+|!#<G5`!#<G$dQ:{!#<G0bO2S>}!#<G,aO2S>~!#<G1]!s>%?0!uX9bO1S?1!#<G,?2!#<G~!#<GJh!#<G&?3!#<GP!ub$4O3S?5!#<GbjO2S?6!#<G,!t&$7!#<GH?0Q?2!#<GggQ4BQ?4!#<GB?0!#<G=b!#<Go?3!#<GR?6!#<GD?8!#<G~!#<G4h!#<G$?9!#<Gfj!#<GN?:!#<G0b!#<G$?;!#<G,b!#<G$?<!#<G8b!#<G$?=!#;_%?<O2S?>O2S??Q1LQ!s?+!sr%24O2S?@O2O2S?AQ;qQ?=Q?>!sM3;rO2S?B!#<G$?=!#<GK?<Q?B!#<GcbQ>b!#<G&b!#<G0?C!#<G'?A!#<G~!#<GLh!#<GS?9!#<G]?DQ!#<G5]O2S?E!#<G/?!$l$$S?F!#<G<?G!#<Gk{!#<G/aO2S?H!#9x,!#9m:{!#<G+a!u=$!#<G@b!#<G6c!#<G=cO3S?I!#<G'?I!#<G5d!#<G$gQ:z!#<G0~O2S?J!#<G+3pO2S?K!#<G1a!s>&L!uX9~O1S?M!#<G-N!#<G~!#<GI?!&>N&S?O!#<GO!ub%PO3S?Q!#<Ga?7O2S?R!#<G+!t&%S!#<GILQ?N!#<Gf?4!v/$P!#<GCL!#<G=~!#<GpO!#<GSR!#<GET!#<G~!#<G3?5!#<G%U!#<Ge?7!#<GOV!#<G0~!#<G%W!#<G,~!#<G%X!#<G8~!#<G%Y!#<G&XO2S?ZO2S?[Q1LQ!s?+!sr%!#6i$\!#<G$]Q;qQ?YQ?Z!sM3!#<G$^!#<G%Y!#<GLXQ?^!#<Gc~Q>~!#<G&~!#<G1_!#<G+]!#<G~!#<GK!#I-$!#<GPU!#<G^`Q!#<G5aO2S?a!#<G0a!x\&b!#<G=c!#<Gj?H!#|R/pO2S?d!#<G-!#9m8?H!#|R+p!u=$!#<G@e!#<G6f!#<G=fO3S?e!#<G+e!#<G5g!#<G$kQ:y!#<G/?KO2S?f!#<G+:!}@$g!#|R1p!s>&h!uX9KO1S?i!#<G-j!#<G~!#<GJQ!#<G'k!#QhP!ub$lO3S?m!#<GbSO2S?n!#<G+!t&%o!#<GIhQ?j!#<GgP!v/$l!#<GCh!#<G<?K!#<Gpk!#<GSn!#<GEp!#<G~!#<G4Q!#<G%q!#<GfS!#<GOr!#<G/?K!#<G%s!#<G+?K!#<G%t!#<G7?K!#<G%u!#<G&tO2S?vO2S?wQ1LQ!s?+!sr%!#6i$x!#<G$yQ;qQ?uQ?v!sM3!#<G$z!#<G%u!#<GLtQ?z!#<Gb?KQ?K!#<G%?K!#<G1{!#<G+y!#<G~!#<GLQ!#<GTq!#<G^|Q!#<G4!#:g$}!#<G0}!x\&~!#<G<@0!#<Gkd!#Qh/hO2S@1!#<G-!#9m9d!#Qh+h!u=$!#<G@i!#<G6j!#<G=jO3S@2!#<G'@2!#<G5k!#<G$oQ:x!#<G0gO2S@3!#<G,lO2S@4!#Qh1h!s>&5!uX9gO1S@6!#<G,@7!#<G~!#<GJm!#<G&@8!#<GP!ub$9O3S@:!#<GboO2S@;!#<G,!t&$<!#<GH@5Q@7!#<GglQ4BQ@9!#<GB@5!#<G=g!#<Go@8!#<GR@;!#<GD@=!#<G~!#<G4m!#<G$@>!#<Gfo!#<GN@?!#<G0g!#<G$@@!#<G,g!#<G$@A!#<G8g!#<G$@B!#;_%@AO2S@CO2S@DQ1LQ!s?+!sr%24O2S@EO2O2S@FQ;qQ@BQ@C!sM3;rO2S@G!#<G$@B!#<GK@AQ@G!#<GcgQ?g!#<G&g!#<G0@H!#<G'@F!#<G~!#<GLm!#<GS@>!#<G]@IQ!#<G4!#:g$J!#<G/@J!x\&K!#<G=L!#<Gj@1!#<G/lO2S@M!#9x,!#9m9@1!#<G+l!u=$!#<G@m!#<G6n!#<G=nO3S@N!#<G+N!#<G5o!#<G$sQ:w!#<G/@!v]$O!#<G,pO2S@P!#<G1l!s>&Q!uX94O1S@R!#<G-S!#<G~!#<GI@!,0r&S@T!#<GP!ub$UO3S@V!#<Ga@<O2S@W!#<G,!t&$X!#<GIQQ@S!#<Gf@9!v/$U!#<GCQ!#<G<@4!#<GpT!#<GSW!#<GEY!#<G~!#<G3@:!#<G%Z!#<Ge@<!#<GO[!#<G/@4!#<G%\!#<G+@4!#<G%]!#<G7@4!#<G%^!#<G&]O2S@_O2S@`Q1LQ!s?+!sr%!#6i$!zv$S@bQ;qQ@^Q@_!sM3!#<G$c!#<G%^!#<GL]Q@c!#<Gb@4Q@!&@;&@4!#<G1d!#<G+b!#<G~!#<GK!#I-$!#<GPZ!#<G^eQ!#<G5lO2S@f!#<G0f!x\&g!#<G=h!#<GkM!#<G/pO2S@i!#<G-!#9m9M!#<G+p!u=$!#<G@q!#<G6r!#<G=rO3S@j!#<G+j!#<G5s!#<G$vQ3!$O<0@PO2S@kQ;?!#<4+p!+\q$@l!uE9PO1S@m!#<4-n!#<4~!#<4JV!#<4'oQ;E!#;IUXO2S@pQ;F!#;6DlQ@n!#;6gU!|g$f!#;6Cl!#;6=P!#;6po!#;6Sp!#;6Eq!#;6~!#;64V!#;6%r!#;6fX!#;6Os!#;60P!#;6%t!#;6,P!#;6%u!#;68P!#;6%v!#;6&uO2S@wO2S@xQ1LQ!s?+!sr%!#5X$y!#;6$zQ;qQ@vQ@w!sM3!#;6${!#;6%v!#;6LuQ@{!#;6cPQ@P!#;6&P!#;61!&LZ+@z!#;6~!#;6LV!#;6Tr!#;6^}Q!#;65pO2S@~!#;60!$$w%A0!#;6<A1!#;6kiO2Q;J!#:{%!#8\9i!#:{'2A!u&$!#:{@t!#:{6u!#:{=uO3SA!#ee+A!#ee6ve!'Es9!s$1g02^L!t4/5?Q8U!t7%O2SA3Q:?Q5?QA3Q:A!s/'D!s/'G!s/'J!s/'M!s/'P!s/'T!s/'W!s/'[!s/'_!s/'c!s/'f!s/'j!s/'n!s/'r!s/'uQ42QA3!+-aGA4O4SA5eQA5g02_Up,2fxQ1Ng02`aSA6Q2^!s%~!s%;9UO1SA7O1!s$mSA8Q5?Q1vQ1yQ42Q1vO1O3SA9!s3$?Q8V!sL%:Q8YQ9eQA4p+02WQ5@Q5A!'2Z,T!'2Z;Q1i!-#e%UQ1lg02b9Q5cQ1mO1SA;Q5?Q8VQ5H!&br$!s4,!'y#%!s9'6!sP/e!sP0f!s40|!s40}!s40~!s4+8R!s=,5I!sK,!+8H$!sK'QQ6;Q6BO2!s7-bQ5gO2SA<!sY'g!s/%g02cBSA=Q8QQ!s+b5d!&ed,A>Q5hO!'SM,SA?Q5l!s81@Q5p!s81AQ5s!s81BQ5w!s81CQ5|!s81DQ61!s81EQ6C!s81FQ6G!s81GQ6K!s81Hg02dJSAIQ2u!+WK$!sE0J!vZ&!uh&!sL%XO2!s71TO2QAJ!s`1!t62L!so1L!sa']!t@3M!sO'E!x9'S!s8'<!xx-T!yE/5U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_O1Q42!}E%3!s$aSAN!+7W$eRSAOg02fXSAP!'/p&`QAM!';f$AOQ!s=&l!s=$L!s=3h!s=$K!s=23!sk%J!sT3a!s=$H!s=3]!s=$G!s=3Y!s=$F!t&3!sk%E!sT3R!s=$D!sT3_!s=$C!s=24}!s=$B!s=22u!s=$A!s=26\!s=$@!s=3S!s=$?!s=3<!s=$>O4Q42QAO!wtCSAQQA7Q!'?t$!'Tm'!'T\'!'TK'!'T:'!'T%'!'Sp'!'S_'!'SN'!'S='9cQ!'@v2_!{|$2Q8!'9n$AR!'AB5!&r~%!sB8`!s=9e!s=9f!s=9|!s=9}!s=9~!s=830!s=85I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=%!'[V8!s$cQ5?Q:>Q68!s/'=!s/&:C!s/'F!s/'I!s/'L!s/'O!s/'S!s/'V!s/'Z!s/'^!s/'b!s/'e!s/'i!s/'m!s/'q!s/'tQ42Q:>!#3nDS!u<'!#Ht$:>O2SATQ!'AB$!uP%6=!#4e%!/>G$A!#;i$U!s%'VQ1HO2SAUQ9XO2SAVQ8VO2SAWQ8XQ!s4$!s/$UQ9XQ8X!sV%Q5aQ6ZO4!#]x$6]!w}%!sYEV!sY+X!sYKR!sY+T!sYKM!sY+O!sYKJ!sY+K!sYKE!sY+G!sYKA!sY+C!sYJ5~!sY+1!sYKz!sY'5|!sYKu!sY+w!sYKr!sY+s!sYKn!sY+p!sYKk!sY+l!sYKf!sY+h!sYJ2s!sY+d!|9&W!#BnC9SAXQ8DQ3P!'l2$g^SAYQ44!+X|$2SAZ!t;$!s9+Q!sU$O4SA[O2Q1GQAZg02hgQ1NQA6QA8Q4LQA9QA:g02ihQ1i!#NY$g02k4SA\!tz$@O2QA4O5Q!+Z4&8QA[O3dQ4Mg02kTSA]Q16f0O1Q16f1!/#8%GQ16f2O1f1f0!+`%';ef3f2O2!s/%1O2O3SA^!#X{$!sI,!+-F$!s/$0!'x9$!ss$3O1!sA$!-OU%SA_QA!%gH$6f4O1!t$$!sB&g02l2f2!tJ%f0n20!#WA&12!s-%0i2c2b!#Y`$ci2d2b!-x?$d!s+$\SA`Q!uM4A_pB112!/h#$!/j3$\SAaf0Q1<Q1kQ4{Q1iO1SA!$pt&1i!w<%!uM$!sK%!uO$Q1<QAbO2O3dO4i2e1HpB212ef4f3!u+&!1>3-Lg02lVSAc!'^i%X!'^i0U!'c`>Adg02m[QAXO1SAef!-`J&!&=c&!1L|$2n_g02ogQ8Yg030oO2QAe!#Lf$yO3SAf!sT$=Q1{!wc%SAg!+]z%!1&C5!u#$322SAh!#Zs%VQAdQAXO4!-Ue4X!#T~%!1'o&!s@%f0Q!+\#$Adg0336!u5&iO2O1g0348SAjQAd!s_$g035?!sG&kO3!sn$!#]{$!#_/%!u=$!vk,Q!vf+Y!vf1V!vf@lQ!v\0!v1+!v$+[!v$8Q!u{+WQAl!u{:Y!u{&W!u{:lQ!uq%QAjQAl!ss&!ub9Q!-Y|H[!t@&Y!si$SAm!-Z#7Z!-Z#$X!-Z#D]!y+%n!uv1!tg-!-dW1!wO1[!wO1X!wO@o!wO=!tN3!wF0YQAo!wF/Am!w/5o!w//o!s\&!w/3!u10\!u11Y!u1@pQAef1!u15!ve+^!yZBZQAp!yZ:\!x@&Z!yZ11!uQ'p!uQ/p!ss&!uQ1!yRJ_!t8&]!yR&q!yR8^!yR%\!yREa!yR%r!yRJ!wA+^!wA1[!'mH>Aef3!w>6{f6f1O2Q!tK3!w;0]!t>&_!t>1\!xY@s!z%0q!wV+4!wV's!wV/!vP$]!wV5!t}47!t}$!vV%b!yCB^!u-&`!u-1]!u-@t!yu:`!xc&^!yu15!uE't!uE/!t6$^!uE1!ysJc!t6&a!ys&u!ys8b!ys%`!ysEef!-quM!w219!w2-d!w2Ba!w2&c!w21`!w2@v!y:0u!vs+8!vs'v!vs/v!t6%!vs2!tR-b!tR&d!tR1a!tR@w!x^:d!wN&b!x^19!ti'w!ti/w!sP%!ti-!x\Jg!t4&e!x\&x!x\8f!x\%d!x\Ei!x\N!vV+d!vV&f!vV1c!#3V?!x#-x!v<+<Q!+w>-g!sv1d!wN@y!vn/y!v2%!vn0!vY3h!vY&!1/w$SAz!tT+=Q4{!#oy%{g036BSA|Q!s%L!sz%;Og037DSA}Q2`Q3<!u>-e!u>7Q!-Tz%!/;G,!#jL%~O2SB!#I=$<@Q!sv+20QB0!s|H!sq&8O2Q!ss%!+CE$<[!ss11!ssG24!sn-2!sn%v!sn12!snG5o!sn-3!sn$=C!sn13!t^HI!sn-4!sn%_!sn14!t^Hv!sn-5!sn%{!sn15!snH{!sn-6!sn$>H!sn16!snG60!sn-7!sn%d!sn17!v>HB!sn-8!sn$?1!sn18!t^HF!sn-9!sn%M!sn19!snH<!sn-:!sn%i!sn1:g038ASB;Q2u!syHNO8O2!s{+<!s{$@6!s{1!ssLS!tn$B<!sv+=!sv%R!svZW!sv%=!sv+>!sv%m!sv1>!syN\!uf-!ss$!#58$SB?!$3m+!#6W$!#5%1!#6W'h!#6W0!t98!#6W&B@QA;!#6W&B@p+02fQAQ!#6W=!$#H&g!#;@0>QA{Q!#6GRgQ;OQ!#6B5fp!#6B>!w0%A!#627A!slH!#623B!#627B!ssG!#62/C!#627C!snG!#62/D!#627D!t^H!#62-E!#627E!t^H!#62-F!#627F!snH!#62-G!#627G!snG!#62/H!#627H!v>H!#62-I!#627I!t^H!#62-J!#627J!snH!#62-K!#627K!#3E3!st=!#6,0L!#6,F!ss=!#6,%L!sv+M!#6,F!sv=!#6,%M!sv+N!#6,7N!syN!#6,9!#Fa$ef0O1QB?QA`Q!#bg'nQA{!#b_&m!#b_2n!#b_+{O!#b_$!#bZ$!#Gq&!21=$mQ1jg039I!s4%O2dO3QA{O3Q3XQ1=QA{!sS$!#6:2k!#6:%i!#Ek$BO!#6='@f0!#6<Si!#6<9hp!#6<DP!#6<7P!slH!#6<3Q!#6<7Q!ssG!#6</R!#6<7R!snG!#6</S!#6<7S!t^H!#6<-T!#6<7T!t^H!#6<-U!#6<7U!snH!#6<-V!#6<7V!snG!#6</W!#6<7W!v>H!#6<-X!#6<7X!t^H!#6<-Y!#6<7Y!snH!#6<-Z!#6<7Z!#3T3!st=!#6<0[!#6<F!ss=!#6<%[!sv+\!#6<F!sv=!#6<%\!sv+]!#6<7]!syN!#6<2SB!#]W$O3i2f1!$M9$ff1Q1nf0O6!#5#4!/|&%2h!#D;0?Q1n!#4}Sh!#4}9gp!#4}D_!#4}7_!slH!#4}3`!#4}7`!ssG!#4}/a!#4}7a!snG!#4}/b!#4}7b!t^H!#4}-c!#4}7c!t^H!#4}-d!#4}7d!snH!#4}-e!#4}7e!snG!#4}/f!#4}7f!v>H!#4}-g!#4}7g!t^H!#4}-h!#4}7h!snH!#4}-i!#4}7i!~=4!st=!#4}0j!#4}F!ss=!#4}%j!sv+k!#4}F!sv=!#4}%k!sv+l!#4}7l!syN!#D;9g039lSBm!#eIFm!#5$%k!#5$%!#eF5l!#eF$j!#eFDo!#eFHf@QBm!tb>l!tb&j!#6d0AQ!2O8'!ts&pfAQ1q!#p$%!tz$k!tz%!1iO={fC!#l7,!1iXAQB^Q8F!tp&!#F=-Q1nQ!#92'!tZ&@!/>n$Bn!t],jQB^p!#8~$!t^,SBo!ta3B!ta-m!ta5SBpO2SBqO2f0Q8FQBnQBq!$r>&!sj'@!,bF$Br!,bF$Bs!sD252O2SBt!,as$Bu!sD2!/l4$6N!/l4$BvO2SBwQ!,j:$1`!,10$BxO1SByO3SBz!se9S!se&{O2SB|!se%!,XY$!#g%'O1SB}O3SB~!sf6W!sf%C0O2SC1Q4{!s^+1SC2O3SC3O2SC4O2SC5O2SC6!#L?%!sm1<!sm&7O2SC8!sm$qO1O3SC9!v]$sQC6!#L$%!w:%k!/hY$1=!ss%f0!vb$!#>M%`QBrf8Q4!%ej$vQ1wQ4~Q5?Q1uQC7!s/&Bv!s/'{!sA'0!s/&!tc&\!tc$!s:01FQ26O1SC:!sB52u!sV9gO1!s?/51Q42Q1u!$8:6SC;!{3%O6!um$uQC5!um252!um23!um+[QBtf8Q52!um,52Q!sy2zQC4g03:FSC<Q1=Q!yJ%!#`%'k!#`%0!#Bw7!#`%&C=g03:dSC>QANQBv!t4$1QByf<QBv!+CS%=QByO2SC?O6QBz!uC&By!u9/By!u9'QC!'ua$!sH$ByO3eQ1{fA!t&$f0O6i2g1ApB212g!uC$~QC3Q!u>&|!u>&C=Q!t_&{!t_'}f<QB{!t_,}O2SC@O6QB~!t_'}!t_0}!t_,@!t_'}!s=$!t_'{!t_%!tZ&!tQ%C1!tQ3C!#4J$1QC2f<QC0!tQ+C2O2SCAO6QC!#T@&C!xE0C2!tQ,A!tQ&C2!s=$!tQ&C0!tQ/!$ji&!tY'8!tY47!tY&!|j&f<QC7!t^+!}#'2SCBO6QC9!tc&!s>&!th/!}R+!tm'!':\$!sR,!sG+!tw'7!tw1QBne!x+$oQBpQ8F!0a@F2jQB!0a>'!z[6!#3|&p!0^MASCCO9!#5`&!0zg+2hO2!0Cy+3SCD!$:b$;h!tE$!#8X'2SCE!sd2!sD/!+oM$C!,+O-!te%f0O2SCG!,DY$C:O!xl$!sJ+!15j%!sp,f!tR$!,6/%CI!+vJ+!#9V&5SCJO2SCKO2SCL!$zI$a!0foM2iQCCO;g03=FSC!s]J,3HLb!wG0j!sq$!wLSQ;=!#M\6i!#Ak:!#M\'!y]$J!+ZG+!+Ml$A\Q1@!sw7j!swDSCNO2SCOO2SCP!x/$4aO!05w'2Q;=O2SCQ!t=Ik!t=FRO2SC!+'O$2p!/vw%!/vt+!t=%T!t=Il!t=FUO2SCV!t=%!/wm/!/y,&!t2Bm!t2FWO2SCX!t2$!0n1K!#SV%o!#SV9n!tEFYO2O3SCZ!~r3n!~rW[O!%Y%+!s+8f0Q;DQ;>eQ3XQ9XQ2`Q9X!wn/!+O]$SC\!%,c%012\SC]Q;!sL$;!%9C$eSC^QCPg03>SSC_Q2`Q!z?%`O6!t#02>Q!z4%C\!y<'!sy%!%73+!%&QW!-p9bWQ4BQ!-obPeQ4Y!+hQ%!-qj+!%&\H!u]&!-o6'4`Q!-no-!&CW$f1!#5q1!%&L%!-nd-OO!-nd3!v}%;i!v}'SCaeQ!s&$PQ!wU8!}L$C\!|T0!wZ6!w]6!,rtD!wRW98!vr$jQ!,eb%gO3SCb!w`H!,f9%!-vA,Cc!y-`!tZ&!x_$Cb!+po$Cd!y<NCd!y<]!s+$U!wE,!-uR'0f1O2Q7i!yH$!$VH%2SCe!-ut,f!s8$fQ20Q1[f3!+TS$Cg!+TS$Ch!z&+Ch!z&@!s+$U!+iD+PBL!y>+fN!#qV%!z;/T!~s&!yc/!z9:!#7N,f0!#BT'\g03?cSCi!01s+!sJ$hfU!%C6H!wZ@kQ4BQ!+ux'!%BKD1}Q<4Q<5!v:$!+lF+!->D0!tfe!+it%s!tfP6Q!%6s$!xI%j!tq@O8!w6/hO3!wZ+O5!#:yQkQ;OQCOO3SCk!#:A2!2@SSO<O;Q!#C+X!t]&l!t]$SO3!#@71!#C7JL!#^0/CR!#A,G!#i,1!#CD%!+Y8';L!#?b520QCU!#@tG!#j32ClO2SCmO2SCn!#CQ6LO2SCo!tJCW!#A4G!tJ4pO2SCq!#C^;!tJ$r!tJCY!#A9G!tJ4sO2SCt!#Ck>!t?:!#BR/o!#BREu!sVH!to4vO2SCw!#DPS!zy%31!#DS830!u#FxO!#q'5Cx!slH!u=4y!#EH$z!~,2!si/!#EHL{!#EHE<FQ<=!#EH7L!#EH,|!#EH/}Q<!#5N$J!#EH&~QCnQ!#EC%lO2SD0!#@l5!{~$C|!#EC~!#ECX!#Dt%a!,$'$D1!#?;MD1!#EQo20Q7i!+Uc$D2!#>X'D2!#E\KQ!#E\5!w>$<J!#E\'D3eQD3eQCnQ!wn8r!wn%!#E\w!#D3p!wv%4!wvO4!#D3l!#Cl'!#Cc$Cg!x#&5!x#,5!#CY\P!#CY5r!}+&!#CY1!x67!#7<,!#CY-Q!#CT0LQ;hfW!#CTkR!#CTRS!#CT~1HQ!+g9%!#CTPTQ!#CILL!#CI&!wJ%!#CIO!#Am%mQ;OQCV!#9:$CmO3!#CQ2lp!#CQ~!#CQ3!te&n!te$X!te&q!#C\$m!tYSQ<>!#;^0p!#A2F!$+n,!#CW&!#:5&<>!#@g9s!#@gF!$,o-D6O2SD7O2SD8!#CR5<>O2SD9!tECv!#@=F!tE0:O2SD;!#CM:!tE%<!tECy!#?EF!tE0=O2SD>!#CH=!t:;!#CN431p!#AMCD?!sVH!#A72D@!s]G!uO0AO2SDB!#D$V!#D'%3!#D'92!u\FC!#D'6DC!slH!ur4!$Qe$!$601DD!ssG!v00EO2O3SDF!#Ds2!sd-!#DsKDG!#DsFaQ<X!#Ds6!yj$!#Ds%DH!#Ds-DIQ<cQ1}Q<!+#T$eSDJQD8!#Ds%!}R%K!#@'4!}G%DH!#Ds~!#Dsb=O3SDL!#?{NL!#Dsv\O2SD!%yj+DM!#DsKS!#Ds4!w>%<e!#Ds+NeQ!s&$8Q!wn8<!wn%!#Ds~!#Dsj!wv$O!wvOO!#Ds~!x#%P!x#,P!#Ds\R!#Ds4!w`%<e!#Ds1!x68!#8g,!#Ds<<>Q;hfY!#Dsj!+u-'!#DsKn!#Ds~1HQ!+op%!#DsPo!#DsL!+o:$3!wJ+!#DsRQCZQ<@QCt!#93$D7O3QC[!#D1a!#;b%0!#;b+Cu!#;2&Cw!t8&;!#DD$o!#9NRQ<Y!#;&0:!#A|F!$ID,!#DD&!+h[&<Y!#@J8D=!#A^F!$JE-DQO2SDRO2SDS!#DD6YO2SDT!tECA!#@TF!tE0UO2SDV!#DD;!tE$W!tECE!#>iF!tE0XO2SDY!#DD>Y!#DDA!#DJ23p!#AlDZ!sVH!#AV3[!s]G!#A@/\!sXG!v/0]O2SD^!#D|Y!|C&5!#E#94!v9F!$T17D_!slH!vO4!$T17D`!ssG!ve0!$T17Da!snG!v{0b!#Eo$c!#Eo2!3ukUSDd!#EoF}Q<s!#Eo7Y!#Eo,e!#Eo/fQ=0Q1}Q=2!#Eo&gQDS!#Eo&!~}$h!#A#5!~r$De!#Eo~!#Eoa6wO3SDi!#@wNi!#Eou2uO2SD!$&B+D!$&BLU!#Eo5!w>$=!#62'SDkeQ!s&$SQ!wn8W!wn%!#Eo~!#Eoi!wv%l!wvOl!#Eo~!x#%m!x#,m!#Eo\T!#Eo5W!}+&!#Eo1!x67!#::,!#Eo=YQ;hf[!#Eok^!#EoQ=;!#Eo~1HQ!+y@%!#EoO=<!#EoMY!#Eo&!wJ%!#EoTzQ<[QD>!#93$DRO3QC{!#Eod!#<U%2!#<U+D?!#;}0D@!#;@&DB!tK&VO3!#Bl1!#F&Jt!#;=0U!#]8GI!#F&2!+r>'<t!#CD9X!#[/G!$hY,DnO2SDoO2SDp!#F&6tO2SDq!tEC]!#B4G!tE/rO2SDs!#F&;!tE$t!tECb!#?lG!tE/uO2SDv!#F&>t!#F&G!#F025p!#BuDw!sVH!#B_3x!s]G!#BI/y!sXG!#B3/z!t2H!vg/{O2SD|!#Fb\!}6&7!#Fe96!vnF}!#Fe7}!slH!w+4~!#Fe7~!ssG!wB/E0!#Fe6E0!snG!wX/E1!sn$!$sp1E1!t^H!wn-E!$yB$E!#ro23!462USE4!#GUE=JQ=@!#GU7t!#GU+E5!#GU-E6Q=LQ1}Q=!+<2$eSE7QDp!#GU&nO2SE8!#Be5qQ1}QE5!#GU~!#GUa<yO3SE9!#B]ME9!#GUu4}O2SE!,YS+E:!#GUKW!#GU5!w>$=N!#GU'E;eQE;eQDpQ!wn8t!wn%!#GU~!#GUi!wv%<!wvO<!#GU~!x#%=!x#,=!#GU\V!#GU5t!}+&!#GU1!x67!#;e,!#GU=tQ;hf]!#GUkz!#GURW!#GU~1HQ!,+N%!#GUPX!#GUMt!#GU&!wJ%!#GUSDFQ<vQDY!#93$DoO3QDG!#GUg!#=H%4!#GX,Z!#GX1[!#<30D\!#;S&D^!t^&s!#Gh$!4TkSQ=A!#=00r!#EHF!%/R,!#Gh&!+}_&=A!#E&9u!#]$G!%0S,E>O2SE?O2SE@!#Gh5=AO2SEA!tEC{!#C:G!tE/BO2SEC!#Gh:!tE%D!tEBE2!#@#G!tE/EO2SEF!#Gh=!t:;!#GnG7p!#C~CEG!sVH!#Ch2EH!s]G!#CR/I!sXG!#C</J!t2H!#B~-K!t2H!wG/LO2SEM!#HH_!~%&9!#HK98!wKFN!#HK6EN!slH!wa4O!#HK6EO!ssG!ww0P!#HK7P!snG!x50Q!#HK7Q!t^H!xK/!%Lt$!%==1ER!t^H!xa/S!#I;$T!#I;2!sd-!#I;LU!#I;FfQ=\!#I;6!~;$!#I;&V!#I;/WQ=hQ1}Q=j!#I;&XQE@!#I;%!#5{$Y!#DK4!#5p$EV!#I;~!#I;a=FO3SEZ!#DCNZ!#I;u3_O2SE[!#D:+[!#I;KY!#I;4!w>%=j!#I;+\eQ!s&$@Q!wn8D!wn%!#I;~!#I;i!wv%]!wvO]!#I;~!x#%^!x#,^!#I;\X!#I;4!w`%=j!#I;1!x68!#=8,!#I;<=AQ;hf_!#I;j!,>c'!#I;Ks!#I;~1HQ!,9B%!#I;Pt!#I;L!,8d$3!wJ+!#I;TcQ=CQDv!#93$E?O3QDd!#I;j!#>;%6!#I>,w!#I>1x!#I>1y!#<F0Dz!#;f&D|!tq&C!#IN$5!#:/RQ=]!#;c0B!#G-G{!#IN3!,2f&=]!#Fh9E!#FhG!%R3,E!}m$`O2SEa!#IN6]O2SEb!tECL!#CfG!tE/cO2SEd!#IN;!tE$e!tECS!#?JG!tE/fO2SEg!#IN>]!#INS!#IT29p!#E/Dh!sVH!#Dq3i!s]G!#D[/j!sXG!#DE/k!t2H!#D/-l!t2H!#Cq-m!sXH!x#/nO2SEo!#J-b!~t&;!#J19:!x$Fp!#J17p!slH!x>4q!#J17q!ssG!xT0r!#J17r!snG!xj0s!#J17s!t^H!y$/t!#J17t!t^H!y>/!$A?$!%`H1Eu!snH!yT/!2Pt$Ew!#Jy2!sd-!#JyLx!#JyE>3Q=x!#Jy7]!#Jy,y!#Jy/zQ>5Q1}Q>7!#Jy&{QEa!#Jy&_O2SE|!#F15bQ1}QEy!#Jy~!#JybbO3SE}!#F%N}!#Jyu:RO2SE~!#Ex+~!#JyK[!#Jy5!w>$>7!#Jy'F0eQF0eQEaQ!wn8e!wn%!#Jy~!#JyjbO3SF!$wCNF1!#Jy~!x#$F!$wL+F2!#Jy\Z!#Jy5e!}+&!#Jy1!x67!#>c,!#Jy=]Q;hfa!#Jykc!#JyQ>@!#Jy~1HQ!,Gt%!#JyO>A!#JyM]!#Jy&!wJ%!#JySE!#H~$F!#93$E`O3QE4!#Jym!#?-%8!#?-+EG!#>V0EH!#=q0EI!#=90EJ!#<Y0EK!#;y&EM!u+&d!#K4$7!#:BRQ=y!#;v0c!#HlF!%tP,!#K4%!,AS'=y!#HN9f!#HNF!%uQ-F3O2SF4O2SF5!#K46yO2SF6!tECn!#DlF!tE07O2SF8!#K4;!tE$9!tECv!#?]F!tE0:O2SF;!#K4>y!#K4Y!#K:2;p!#F8CF!sVI!#Ez2F=!s]G!#Ed-F>!sXG!#EN-F?!t2H!#E8,F@!t2H!#Dz,FA!sXH!#Dd,FB!sXG!x_0CO2SFD!#Kle!#3g%=!#Ko9<!x]FE!#Ko6FE!slH!xs4F!#Ko6FF!ssG!y10G!#Ko6FG!snG!yG0H!#Ko6FH!t^H!y]/I!#Ko6FI!t^H!ys/J!#Ko6FJ!snH!z1/!#8T$!&,91FK!snG!zG0LO2O3SFM!#L_2!sd-!#L_KFN!#L_FOQ>E!#L_7y!#L_+FO!#L_-FPQ>QQ1}Q>!+gp$eSFQQF5!#L_%!#8y$R!#Go4!#8n$FO!#L_~!#L_b~O3SFS!#GgNS!#pZvaO2SFT!#G^+T!#L_K]!#L_4!w>%>S!#L_+UeQ!s&$5Q!wn89!wn%!#L_~!#L_j!wv$V!wvOV!#pZ~!x#%W!x#,W!#L_\\!#L_4!w`%>S!#L_1!x68!#@6,!#L_=yQ;hfc!#L_j!,]U'!#L_K\!#L_~1HQ!,X4%!#L_P]!#L_My!#L_%!wJ&!#L_TTQ={QEg!#93$F4O3QEU!#L_p!#?y%:!#Lb,h!#Lb1i!#Lb1j!#Lb1k!#Lb1l!#<l0Em!#<4&Eo!u?&8!#Lr$9!#:URQ>F!#<10!&mu,!#iL=!&AT+!#Lr&!,Q~&>F!#Hx8F!$|?,!#dK=!&BU,FXO2SFYO2SFZ!#Lr5>FO2SF[!tECC!#GXG!tE/\O2SF]!#Lr:!tE%^!tECL!#B@G!tE/_O2SF`!#Lr=!t:;!s+P!td,=p!#GADa!sVH!#G'3b!s]G!#Fm/c!sXG!#FW/d!t2H!#FA-e!t2H!#F'-f!sXH!#Em-g!sXG!#EW/h!u>H!y?/iO2SFj!#MRh!#4Z%?!#MU9>p!y:Ek!#MU7k!slH!yP4l!#MU7l!ssG!yf0m!#MU7m!snG!y|0n!#MU7n!t^H!z:/o!#MU7o!t^H!zP/p!#MU7p!snH!zf/q!#MU7q!snG!z|0!#vN$!&Sh1Fr!v>H!{:/!2`8$Ft!#NE2!sd-!#NELu!#NEFkQ>a!#NE6>F!#NE,v!#NE/wQ>mQ1}Q>o!#NE&xQFZ!#NE&XO2SFy!#IU5[Q1}QFv!#NE~!#NEa>KO3SFz!#IMNz!#s~vYO2SF!,An+F{!#NEK_!#NE5!w>$>o!#NE+|eQ!s&$ZQ!wn8^!wn%!#NE~!#NEi!wv%!#xvNF}!#s~~!x#%!#y#+F~!#NE\^!#NE5^!}+&!#NE1!x67!#Aa,!#NE<>FQ;hfe!#NEkL!#NERx!#NE~1HQ!,j2%!#NEPy!#NEL!,iT$3!wJ+!#NETwQ>HQF;!#93$FYO3QEx!#NEs!#@l%<!#@l+F<!#@<0F=!#?W0F>!#>w0F?!#>?0F@!#=_0FA!#=#0FB!#<G&FD!uR&]!#NX$;!#:hRQ>b!#<D0!%D$-!#k+<!&h>+!#NX&!,d7&>b!#Kr9!%Bi-<!t#FSG0O2SG1O2SG2!#NX6bO2SG3!tECi!#GRG!tE/4O2SG5!#NX;!tE$6!tECs!#@sG!tE/7O2SG8!#NX>b!#NXe!#N^2?p!#HJCG9!sVH!#H42G:!s]G!#Gv-G;!sXG!#G`-G!uAH!#GJ-G=!t2H!#G4,G>!sXH!#Fv,G?!sXG!#F`-G@!u>H!#FJ,GA!t2H!yw/BO2SGC!#O8k!#5M%A!#O;9@p!yoED!#O;6GD!slH!z,4E!#O;6GE!ssG!zC0F!#O;6GF!snG!zY0G!#O;6GG!t^H!zo/H!#O;6GH!t^H!{,/I!#O;6GI!snH!{C/J!#O;6GJ!snG!{Y0K!#O;6GK!v>H!{o/!'>b$!&{}1GL!t^H!|,/MO2O3SGN!#P'2!sd-!#P'KGO!#P'E?8Q>}!#P'7b!#P'+GP!#P'-GQQ?:Q1}Q?!,5R$eSGRQG2!#P'%!#;w$S!#K;4!#;l$GP!#P'~!#P'bgO3SGT!#K3MGT!#P'v]O2SGU!#K&'GU!#P'Ka!#P'4!w>%?!6@1+GVeQ!s&$2Q!wn86!wn%!#P'~!#P'j!wv$W!wvOW!#P'~!x#%X!x#,X!#P'\`!#P'4!w`%?<!#P'1!x68!#C4,!#P'=bQ;hfg!#P'kh!#P'Q?E!#P'~1HQ!,}n%!#P'O?F!#P'Mb!#P'%!wJ&!#P'SFMQ>dQF`!#93$G1O3QFN!#P'v!#A_%>!#P-,a!#A/0Fb!#@J0Fc!#?j0Fd!#?20Fe!#>R0Ff!#=r0Fg!#=:0Fh!#<Z&Fj!ue&5!#P>$=!#:{RQ>~!#<W0!'i7,!#Mv=!'8f+!#P>%!,x-'>~!#LD8G!#xq->!t#FSGYO2SGZO2SG[!#P>6!sJ$\!tECB!#G~G!tE/]O2SG^!#P>;!sJ$_!tECM!#@>G!tE/`O2SGa!#P>>~!#P>k!#PD2Ap!#ISDb!sVH!#I=3c!s]G!#I#/d!sXG!#Hi/e!t2H!#HS-f!t2H!#H=-g!sXH!#H#-h!sXG!#Gi/i!u>H!#GS-j!t2H!#G=-k!sXH!zW/lO2SGm!#Pvn!#6@%C!#Py9Bp!zLEn!#6p0!}+&n!slH!zb4o!#7U0!ss&o!ssG!zx0p!#850!sn&p!snG!{60q!#8m0!sn&q!t^H!{L/r!#9M0!sn&r!t^H!{b/s!#:,0!sn&s!snH!{x/t!#:e0!sn&t!snG!|60u!#;E&!sn0u!v>H!|L/v!sn$!#Py2v!t^H!|b/!%$I$!'Mx1Gw!snH!|x/xO2O3SGy!#Qi2!sd-!#QiLz!#QiFTQ?J!#Qi7~!#Qi,{!#Qi/|Q?VQ1}Q?X!#Qi&}QG[!#Qi&YO2SG~!#Ly5\Q1}QG{!#Qi~!#Qia?4O3SH0!#LqMH0!#QivaO2SH1!#Lh'H1!#QiKc!#Qi5!w>$?X!#Qi'H2eQH2eQG[Q!wn8_!wn%!#Qi~!#Qii!wv%3!wvO3!#Qi~!x#%4!x#,4!#Qi\b!#Qi5_!}+&!#Qi1!x67!#D_,!#Qi=~Q;hfi!#Qij!-@Y'!#QiKa!#Qi~1HQ!-;8%!#QiPb!#QiM~!#Qi&!wJ%!#QiTtQ?1QG8!#93$GZO3QFu!#Qiy!#BR%@!#BR+G9!#Az0G:!#A=0G;!#@]0G<!#?}0G=!#?E0G>!#>e0G?!#>,0G@!#=M0GA!#<m&GC!ux&^!#Q|$?!#;6RQ?K!#<j0!'n33!#Ob=!'bt-!#R+&!-5k&?K!#OF9`!t/4@!t/HSH5O2SH6O2SH7!#R45?KO2SH8!tMC!'bd3!#IB=!tM19O2SH:!#R<:!tM%;!tMCx!tM4B!tMJ<O2SH=!#RD=!tB;!s+b!tx,C!tx;!#J|+H>!sVH!#Jf2H?!s]G!#JP-H@!sXG!#J:-HA!t2H!#I|,HB!t2H!#If,HC!sXH!#IP,HD!sXG!#I:-HE!u>H!#H|,HF!t2H!#Hf,HG!sXH!#HP,HH!{?4!s^=!{?1IO2SHJ!#S+q!#7[%E!#S/9Dp!{1EK!#830!{w%HK!slH!{G4L!#8p0!ss&L!ssG!{]0M!#9P0!sn&M!snG!{s0N!#:00!sn&N!t^H!|1/O!#:h0!sn&O!t^H!|G/P!#;H0!sn&P!snH!|]/Q!#<$0!sn&Q!snG!|s0R!#<`0!sn&R!v>H!}1/S!#=@&!sn0S!t^H!}G/!+40$!#S/1HT!snH!}]/!+40$!'z%1HU!}s4!st=!}s1VO2O3SHW!#T#2!sf-!#T#KHX!#T#FpQ?f!#T#6?K!#T#+HY!#T#-HZQ?rQ1}Q?!0I_$eSH[QH7!#T#%!#?=$\!#O74!#?2$HY!#T#~!#T#bPO3SH!%crNH]!$w6vpO2SH!%ci+H^!#T#Ke!#T#4!w>%?t!#T#+_eQ!s&$7Q!wn8;!wn%!#T#~!#T#j!wv$`!wvO`!$w6~!x#%a!x#,a!#T#\d!#T#4!w`%?t!#T#1!x68!#FB,!#T#<?KQ;hfk!#T#kQ!#T#R}!#T#~1HQ!-Rp%!#T#P~!#T#L!-R:$3!wJ+!#T#SGNQ?MQGa!#9;$H6O3QGO!#T#|!#CM%B!#T&,b!#Bu0Gc!#B80Gd!#AX0Ge!#@x0Gf!#@@0Gg!#?`0Gh!#?$0Gi!#>H0Gj!#=h0Gk!#=0&Gm!v3&:!#T:$A!#;IRQ?g!#=,/!#Q_L!+78$H9!#=,%!#T:%!-M^'?g!#P$8!#QAL!t/&!+d]'HbO2SHcO2SHd!#T:6gO2SHe!tMRC!tMCI!tM+fO2SHg!#T:;!tM$h!tMRD!tMCV!tM+iO2SHj!#T:>!tBJE!tBB!s\%!s+b!t=F!#Le,k!sVH!#LO3l!s]G!#L9/m!sXG!#K{/n!t2H!#Ke-o!t2H!#KO-p!sXH!#K9-q!x>H!#J{-r!u>H!#Je-s!t2H!#JO-t!sXH!#J9-u!z\N!#I{0v!s0+wO2SHx!#Tzt!#8V%G!#T}9Fp!{>Ey!#9-0!|+%Hy!slH!{T4z!#9k0!ss&z!ssG!{j0{!#:K0!sn&{!snG!|$0|!#;'0!sn&|!t^H!|>/}!#;c0!sn&}!t^H!|T/~!#<C0!sn&~!snH!|j-I0!#<{0!sn%I0!snG!}$/I1!#=[0!sn&1!v>H!}>-I2!#>;0!sn&2!t^H!}T-I3!#>s&!sn03!snH!}j-I!,%A$!#T}1I4!~$4!st=!~$0I!,%I$!+P$@!ss>!#:S$I5!sv+6O2O3SI7!#Uu2!si-!#UuKI8!#UuE@=Q@3!#Uu7g!#Uu+I9!#Uu-I:Q@?Q1}Q@!0c5$eSI;QHd!#Uu&bO2SI<!#Q,5eQ1}QI9!#Uu~!#UublO3SI=!#P}MI=!$&vvhO2SI!0TK+I>!#UuKg!#Uu5!w>$@A!#Uu'I?eQI?eQHdQ!wn8h!wn%!#Uu~!#Uuj!wv$@!wvO@!$&v~!x#%A!x#,A!#Uu\f!#Uu5h!}+&!#Uu1!x67!#G},!#Uu=gQ;hfm!#Uukm!#UuQ@J!#Uu~1HQ!-lF%!#UuO@K!#UuMg!#Uu&!wJ%!#UuTyQ?iQH=!#9;$HcO3QGz!#Uu~!#DH&D!#DH+H>!#Cp0H?!#C30H@!#BS0HA!#As0HB!#A;0HC!#@[0HD!#?{0HE!#?C0HF!#>c0HG!#>'0HH!#=K&HJ!vF&g!#V0$C!#;\RQ@4!#=@?!#SX<!+eJ$Hf!#=@%!#V0&!-gG&@4!#S:b!t/&i!#>I'BO2SICO2SID!#V05@4O2SIE!tMRE!tMCw!tM+FO2SIG!#V0:!tM%H!tMRF!tMBI6!tM+IO2SIJ!#V0=!tBKG!tBB!s\S!#Vfw!t=<!#NN+IK!sVH!#N82IL!s]G!#Mz-IM!sXG!#Md-IN!t2H!#MN,IO!t2H!#M8,IP!sXH!#Lz-Q!x>H!#Ld-R!u>H!#LN-S!t2H!#L8-T!sXH!#Kz-U!z\N!#Kd0!#_g'IW!s0+XO2SIYO2SIZ!#Vsu!#9T%I!#Vv9Hp!{NE[O2SI\!#Vy4I[!soH!{g4]O2SI^!#V|4I]!svG!|$0_O2SI`!#W#4I_!sqG!|A0aO2SIb!#W&4Ia!tdH!|Z/cO2SId!#W,4Ic!tdH!|s/eO2SIf!#W04Ie!sqH!}4/gO2SIh!#W35g!sqG!}M0iO2SIj!#W65i!vJH!}f/kO2SIl!#W95k!tdH!~#/mO2SIn!#W<5m!sqH!~@/oO2SIp!#W?5o!~Y4!sw=!~Y1qO2SIr!#WBD!sv=!#WB%q!sy+sO2SIt!,$GC!sy>!#=|%s!sy+uO2SIv!+-~3!si/!#X=J!#X:FYQ@O!#X:6@4!#X:,w!#X:/xQ@[Q1}Q@]!#X:&yQID!#X:%!#C&$z!#SJ4!#Bw$Iw!#X:~!#X:a@9O3SI{!#SBN{!#X:vlO2SI|!#S9+|!#X:Ki!#X:4!w>%@]!#X:+}eQ!s&$DQ!wn8H!wn%!#X:~!#X:i!wv%~!wvO~!#X:~!x#$J0!x#+J0!#X:\h!#X:4!w`%@]!#X:1!x68!#J/,!#X:<@4Q;hfo!#X:j!/5Z'!#X:Kf!#X:~1HQ!/09%!#X:Pg!#X:L!//[$3!wJ+!#X:SHWQ@6QHj!#98$ICO3QHX!#X:~!#Eg,F!#X=,!%qG1H!%pb1H!%p&1H!%oJ1H!%nj1H!%n21H!%mR1H!%lr1Hs!#X=1t!#X=1u!#X=&!s6&!$rZ$@6QHx!vY&G!#XM$E!#;lRQ@P!#?F0F!#UxM!,=y0!#XM$k!#</&P!#T;8II!#UZM!t//SJ1O2SJ2O2SJ3!#XM6PO2SJ4!tMCX!#MQM!tM15O2SJ6O2SJ7!#XP9!tP$8!tPCu!#AUM!,A{12O!uz$9!#XM8P!$\k>!tB3I!#BqA!s\S!#XSw!t=<!#P'+J:!sVH!#Oj2J;!s]G!#OQ-J!tgH!#O8-J=!t2H!#Nw,J>!t2H!#N^,J?!sXH!#NE,J@!x>H!#N+,JA!u>H!#Mk,JB!t2H!#MR,JC!sXH!#M9,JD!z\N!#Lx/JE!s0+F!s0+G!stN!~v1HO2SJIO2SJJ!#Y5x!#:O%K!#Y89Jp!|3E!$_/7JK!slH!|I4!$_/7JL!ssG!|_0!$_/7JM!snG!|u0!$_/7JN!t^H!}3/!$_/7JO!t^H!}I/!$_/7JP!snH!}_/!$_/7JQ!snG!}u0!$_/7JR!v>H!~3/!$_/7JS!t^H!~I/!$_/7JT!snH!~_/!$_/7J!#dJ4!st=!~u1V!#B4&!sv/!ssM!#;H$J!#e8'J!,lI$!#XiA!sv=!#<v$J!#e~'J!,lQ$!,Z21JX!syN!,Z24!#Y[0!s`-!#Y[nqQ@k!#Y[7P!#Y[+J!$af/JZQ@sQ1}Q@u!#Y[%J[QJ3!#Y[%!#D8$!$\v5!#D,$J!$af~!$afb@UO3SJ!$afNJ!$afv:pO2SJ!$af+J!$afLk!#Y[4!w>%@u!#Y['J_eQ!s&$3Q!wn88!wn%!#Y[~!#Y[j!wv$!$afNJ!$af~!x#&!$af+J!$af]j!#Y[4!w`%@u!#Y[1!x68!#K=,!#Y[=PQ;hfq!#Y[kV!#Y[R~!#Y[~1HQ!/N^%!#Y[OA0!#Y[MP!#Y[%!wJ&!#Y[SI7Q@RQIJ!#92$J2O3QI8O;Q8F!#F%{H!#F%+IKO2SJbO3SJc!#EW+ILO2SJdO3SJe!#Dx+IMO2SJfO3SJg!#DF+INO2SJhO3SJi!#Cl+IOO2SJjO3SJk!#C:+IPO2SJlO3SJm!#B`+IQO2SJnO3SJo!#B-+IRO2SJpO3SJq!#AT+ISO2SJrO3SJs!#@z+ITO2SJtO3SJu!#@H+IUO2SJvO3SJw!#?n+IVO2SJxO3SJy!#?4+IWO2SJzO3SJ{!wV$YO3SJ|!wY$6O3SJ}!#<{2G!#<{TSJ~!9:v&QJ}O1SK0!s4$XQ1Yp+03IQJ}O3SK1Q1ZQJ}Q!6Lc&K2O2SK3O2g03A2!y&IJ}QJ~QJ~f0g03B8!u12!u6/!#?r+!u@,!uH3!uM,!uR,!uW,!u\,!ua&!#]R$3PQ1C!t9$O!,g/$!$6k$!s3-HPO2Q;`!-8q$!t5$!sP/P!s3-BC!s3&H!t>$!s3-S!s3/MCO2OPO>Q8FQK0QK3g03CWQ3J!{]%J}p+03<g03DiSK4!s;&|Q@PQJ6Q!s7+{Q@4QIY!s7,yQ?gQJz!s7,wQ?KQJx!s7,uQ>~QJv!s7,sQ>bQJt!s7,qQ>FQJr!s7,oQ=yQJp!s7,mQ=]QJn!s7,kQ=AQJl!s7,iQ<tQJj!s7,gQ<YQJh!s7,eQ<>QJf!s7,cQ;LQJd!s7'!s<%;=QJbg03F!s;%!,e,%LQ!3+X4!#]F$I!2K'$2O2!zB$G=SK5Q9X!#]d/J:O2SK6O2Q9X!,b-%!3+o'!z~$7O2SK8Q3@QK7QC\!#?:+f0Q2`!#Dj&:O2O6Q;np+03:f2!/]J%!s^+;iO2SK9O2!s<1!3,A$K:Q;qQK8QK9!sB-s!/\~$K!1VmCK7QK7!-@=%!t|%;!3+O$Q!3%b,K:!/\-;!3%n$!#T?&2SK<Q3yQ!6,R%qQA~!#>@,000SK=!3%k/!s_&!3%p3K>!3%p/!sm0!sF$?Q<3Q!2|l,:!2|l&7O3SK@!#:V,!/ZG5i2h!2|Q%!#?S$hi2i!s7&5!s7$i!s+$aO!2}%$!-4V$!/Zo%Q;D!#?Y+C]QC!yF'JbO2SKA!#|c&KO2SKBO6SKCO8!z%&!2oe2!z%+^!z%,Q!y|6;O2SKD!y|0L!wt&E!yr'|!yr:;!yr$<M!yr2!s^'<JO2SKF!yr&!s<+!2pV$KG!yr$EQKF!sB-!2pK%KE!yrIK;!2pK%!2oH,KG!yg<K<QK=QK>QK?Q<RQ<UQ!x<C!x1%!w~D<F!w~-}QC~!w~'dO2SKH!w~'LO2SKIO6SKJ!w~,!2_O1!w~+`!w~A<O2SKK!w~/<>!w~&L!vl&DH!w~:<!w~%h!w~2!s^'<eO2SKM!w~&!s<+!2`@$KN!w~$LQKM!sB-!2`5%KL!w~MeQ<kQ!2_2,KN!w~ImQ<p!w~la!w~,DIQDJ!w~'fO2SKO!w~'MO2SKPO6SKQ!w~+!2O-2!w~+b!w~A=O2SKR!w~0Y!w~&S!w~'e!w~:=!w~$=5!w~2!s^'=!wf$T!w~&!s<+!2Ow$KU!w~$SQKT!sB-8!w~&S!w~L!2Ol$!2Ni,KU!w~H=:Q==!w~l}!w~-fQDg!w~'hO2SKV!w~'NO2SKWO6SKX!w~,!2>e1!w~+d!w~A>O2SKY!w~0t!w~&Z!vl&E5!w~:>!w~%Q!w~2!s^'=!tv$[!w~&!s<+!2?V$K\!w~$ZQK[!sB-!2?K%KZ!w~MNQ=TQ!2>H,K\!w~IVQ=Y!w~k=J!w~,E6QE7!w~'jO2SK]!w~'OO2SK^O6SK_!w~,!2-D1!w~+f!w~A?O2SK`!w~/=A!w~&a!w~'V!w~:?!w~%m!w~2!s^'=!u+$b!w~&!s<+!2/5$Kc!w~$aQKb!sB-!2/&%Ka!w~MjQ=pQ!2-#,Kc!w~IrQ=u!w~lf!w~-WQE!w&'JlO2SK!$nw&IPO2SKeO6SKf!w~+!1u{2!w~+h!w~A@O2SKg!w~0]!w~&h!w~'y!w~:@!w~$>:!w~2!s^'>!sl$i!w~&!s<+!1vl$Kj!w~$hQKi!sB-!1va%Kh!w~L!1va$!1u^,Kj!w~H>?Q>B!w~k>3!w~-zQE{!w~'nO2SKk!w~'QO2SKlO6SKm!w~,!1eZ1!w~+j!w~AAO2SKn!w~0y!w~&o!vl&FO!w~:A!w~%V!w~2!s^'>SO2SKp!w~&!s<+!1fK$Kq!w~$oQKp!sB-!1f@%Ko!w~MSQ>YQ!1e=,Kq!w~I[Q>^!w~lO!w~,FPQFQ!w~'pO2SKr!w~'RO2SKsO6SKt!w~,!1U91!w~+l!w~ABO2SKu!w~/>F!w~&v!w~'v!w~:B!w~%r!w~2!s^'>oO2SKw!w~&!s<+!1V&$Kx!w~$vQKw!sB-!1Uw%Kv!w~MoQ>uQ!1Tt,Kx!w~IwQ>z!w~lk!w~-wQFx!w~'rO2SKy!w~'!{-$zO6SK{!w~+!1Dp2!w~+n!w~ACO2SK|!w~0b!w~&}!vl&GP!w~:C!w~$??!w~2!s^'?<O2SK~!w~&!s<+!1Ea$L0!w~$}QK~!sB-!1EV%K}!w~L!1EV$!1DS,L0!w~H?DQ?G!w~k?8!w~,GQQGR!w~'tO2SL1!w~'TO2SL2O6SL3!w~,!14O1!w~+p!w~ADO2SL4!w~0~!w~%L5!w~'{!w~:D!w~%[!w~1!s^+?XO2SL6!w~%!s<,!15@$L7Q;qQL5QL6!sB-!155%L5!w~MXQ?^Q!142,L7!w~I`Q?c!w~lT!w~-|QG}!w~'vO2SL!,R7&IUO2SL9O6SL:!w~,!0|-1!w~+r!w~AEO2SL;!w~/?K!w~&<!vl&HY!w~:E!w~%w!w~2!s^'?!z+$=!w~&!s<+!0|w$L>!w~$<QL=!sB-!0|l%L<!w~MtQ?zQ!0{i,L>!w~I|Q@0!w~lp!w~,HZQH[!w~'xO2SL?!w~'VO2SL@O6SLA!w~+!0ke2!w~+t!w~AFO2SLB!w~0g!w~&C!vl&I9!w~:F!w~$@D!w~2!s^'@AO2SLD!w~&!s<+!0lV$LE!w~$CQLD!sB-!0lK%LC!w~L!0lK$!0kH,LE!w~H@IQ@L!w~k@=!w~,I:QI;!w~'zO2SLF!w~'WO2SLGO6SLH!w~,!0[D1!w~+v!w~AGO2SLI!w~/@4!w~&J!w~'w!w~:G!w~%`!w~2!s^'@]O2SLK!w~&!s<+!0\5$LL!w~$JQLK!sB-!0\&%LJ!w~M]Q@cQ!0[#,LL!w~IeQ@h!w~lY!w~-xQIyQI!'>T&IXO2SLMO6SLN!ws,!0L%&J9!w^-JJ!wK-P!wK&O!v9&J!#5K:H!wK%x!wK2!s^'@uO2SLP!wK&!s<+!0LJ$LQ!wK$OQLP!sB-!0L?%LO!wKMuQ@{Q!0K<,LQ!wKI}QA1!wKlq!wK,JZQJ[QJ!%r0&J5O2SLRO6SLSO8O5Q8FQK1QK2g03GYSLT!#zo+!#v[&!s:/!#v^&!s:/!#va&!s:/!#vd&!s:/!#vg&!s:/!#vj&!s:/!#vm&!s:/!#vp&!s:/!#vs&!s:/!#vv&!s:/!#vy&!s:/!#v|&!s:/!#w#&!s:/!#w&&!s:,p!#w,+p!+'T$DQKC!$161Q1Y!-Af7HgSLUQ!5I-$!7Bf%21O4SLVQ!0$$$!s>$O2SL!5IT&1HQ!-jg$4SLXQ5?Q!s@/BxQ3pO4Q42QLWO1SLYO3SLZO3SL[!->~$QLUQLXQLZ!s5%g03J6SL\!s`%QL!tt%h!$2beV!s+$k!66;$L]Q!-CDS!-AY$2BO2SL^!-COC1}QBxQ;=O2!'@He;!$>G,L]!%t7$L_!$4}O6Q20QL^!%s;$L`!u3D;iQ20!x-&2SLaO2eO7O5O5!yS-hO3eQKAQKBO6O9Q<FQKJ!y~7!-+33LUQLVQL[!-$N$!xq-!s5%!xl/L!xlh!x^&!-+NOL^!-+NC!xS&L!xSh!-+Z$!xERTQ!x:F<JQ!x/6!-+i&KHQKI!x/%aQKQ!x/6!,kG4!x/+<>!x/0!s5&!x/-!s8%!x/j!,kbPL^!,kbC!x/%<>!x/ib!x/Vo!x/He!x/6!,k}'KOQKP!x/%}QKX!x/7Y!x/=Y!x/1Y!x/4Y!x/o^!x/R!,QzB!x/&Y!x/i~!x/U=<!x/G=2!x/7!,R=&KVQKW!x/$=JQK_!x/7t!x/=t!x/1t!x/4t!x/oz!x/SW!x/Ht!x/h!,6`$!x/RX!x/HN!x/7!,6o&K]QK^!x/%fQKf!x/6!+q,4!x/+=A!x/0!s5&!x/-!s8%!x/j!+qHPL^!+qHC!x/%=A!x/ig!x/Vt!x/Hj!x/6!+qc'KdQKe!x/$>3QKm!x/7]!x/=]!x/1]!x/4]!x/oc!x/R!+RVB!x/&]!x/h!+Rb$!x/Q>A!x/G>7!x/7!+Rq&KkQKl!x/%OQKt!x/7y!x/=y!x/1y!x/4y!x/n!+1~PL^!+1~C!x/&y!x/iP!x/V]!x/HS!x/7!+2A&KrQKs!x/%kQK{!x/6!'gM4!x/+>F!x/0!s5&!x/-!s8%!x/kL!x/Sx!x/G>F!x/il!x/Vy!x/Ho!x/6!'h''KyQKz!x/$?8QL3!x/7b!x/=b!x/1b!x/4b!x/oh!x/R!'ClB!x/&b!x/h!'Cx$!x/Q?F!x/G?<!x/7!'D/&L1QL2!x/%TQL:!x/7~!x/=~!x/1~!x/4~!x/n!&v2PL^!&v2C!x/&~!x/iU!x/Vb!x/HX!x/7!&vM&L8QL9!x/%pQLA!x/6!&Mw4!x/+?K!x/0!s5&!x/-!s8%!x/kQ!x/S}!x/G?K!x/iq!x/V~!x/Ht!x/6!&NU'L?QL@!x/$@=QLH!x/7g!x/=g!x/1g!x/4g!x/om!x/R!%|LB!x/&g!x/h!%|X$!x/Q@K!x/G@A!x/7!%|g&LFQLG!x/%YQLN!x/6!%O~4!x/+@4!x/0!s5&!x/-!s8%!x/j!%PAPL^!%PAC!x/%@4!x/iZ!x/Vg!x/H]!x/6!%P\+ZQLM!x/%qQLS!x/7P!x/=P!x/1P!x/4P!x/oV!x/S~!x/HP!x/ir!x/UA0!x/Hu!x/7!${0'7QLR!x/$1!1Jb&1`Q;f!/OL$;fQ4xO!$m?$KDSLbQJI!$z=PJQ;OQK6O3SLcQ<@QKDO3SLdQ<[QKKO3SLeQ<vQKRO3SLfQ=CQKYO3SLgQ=_QK`O3SLhQ={QKgO3SLiQ>HQKnO3SLjQ>dQKuO3SLkQ?1QK|O3SLlQ?MQL4O3SLmQ?iQL;O3SLnQ@6QLBO3SLoQ@RQLIO3Q@mf1QLbQLIQ!s<$!s4&BQ!sU$!s4&;Q!sn$!s4&4Q!t/$!s4%K|Q!tH$!s4&uQ!ta$!s4&nQ!tz$!s4&gQ!u;$!s4&`Q!uT$!s4&YQ!um$!s4&RQ!v-$!s4&KQ!vG$!s4&DQ!v`$!s4&6!v{'f1p+039!4s^%5!s$?!yS$!$#8&K2e!/Z:$i2j4HBT!1UG$j!s+%i2k3HBT!s3$k!s+-j!s+-!s>~!s>YQ8FQCDQCLp+02f!s4$EQCKQ1HQCHg03LLSLp!z|KCk!%HQ2C!%E|,!/Tt=!%HQ2LqO2O3SLr!%HT2Lq!svG!%HT-L!+I~$Lt!/jn,0Q;^Q5OO1SLu!$t],LvO2O!%D+0Ls!t>G!%H|-LwO2SLx!%I#4Lw!u1H!%I#,LyO2SLz!%I&4Ly!tdH!%I&,L{O2SL|!%I,4L{!sqH!%I,,L}O2SL~!%I04L}!sqG!%I0-M0O2SM1!%I34M0!vJH!%I3,M2O2SM3!%I64M2!tdH!%I6,M4O2SM5!%I94M4!sqH!%I9,M6O2SM7!%I<4M6QB;QLv!swHNO8SM!%I?,M9!%I?9!svJSO8SM:O2QM!&l<&SM;!%IB9!syJWO8SM<O2QM;!sy+!'Dp$5OQ@P!ul'=!syN!%W'/M>Q!#45C!~A2!~D&NO1SM?!~D,!~N-M@!~N$!}c'!|x'!|5'!{J'!z_'!yt'!y1'!xF=M@Q!wv0A!wv:M@Q!wN%A!sQ+!&DG$5NQ@4!sN1!v{$B!sN+C!v-B!v'5!v-&MO1SMD!v-7!v8/E!v8{E!v81!&FF$5MQ?g!ue-E!v5&!%]T'MG!ue?!ub8!ue&LO1SMH!ueA!uo/I!uoe5LQ?K!ul1I!ul1J!uD<!uA;!uD&KO1SMK!uDK!s0,!uK]5KQ>~QM6!u$9!t}>!u$&JO1SML!u$U!u2_5JQ>bQM4!u&6!u#A!u&&IO1SMM!u&_!u4W5IQ>FQM2!u+3!u%D!u+%30O1SMN!u+i!u6O30Q=yQM0!u-0!u'G!u-%2~O1SMO!u-s!u8G2~Q=]QL}!u0,!u,J!u0&}O1SMP!u0}!u:?2}Q=AQL{!u2&!u/M!u2&|O1SMQ!u2~!u2+!u<72|Q<tQLyQLpQLtQ2f!u1K!u4&fO1SMR!u4~!u46!u>/SMSQLw!u4$rQ2eQ<>QLsQLpQCkQ2`Q;LQLqQLpp+02k!1XF';=QC!#W+$LQCGQ3@f!uC%!1h`&SM!5#i$!1y['!t?&f1O2SMU!1sg$MTO2SMVO2Q1LQ!s;'!th0WQ;qQMUQMV!sF,!$Sn+!sQ'1SMXO2g03N1!sS$UQ3Pp-0QMUO2Q1G!s1%QMUO3eO3!$Tc?f1f!5Nj%f1O2QMTQMXQ!5GXM;z!v@+!tk&Q;`O<!$UP'MW!$UP:!2$79!6D]-!6[u/6!7i[-!s2G!#\t+!%_p8!1zVV!5P{%!6E6$9O2SM!8ERHMYQ6vQ!8Nj'!5G%-H!%_bG!2%j&!z<-!yN-f2!%_B3Of!9Nu+33Q!$N#%<Q24f7!zg$2`!0-l37O3O5f7f5O!%dr-!%G\7l3Hj!#Y6$li2m2Hj!tt$mi2n1!s1%ng03NW!|R%MTO2!3XI&;YQ1LQ!5Vv-!6l3'MZ!s>/5OO2SM!%6e%!|^,!um,SM\!s>/C:O2SM]O2SM^!|S$ZQM[QM\QM]Q!5Wb,!{1$}Q!5WX5;`!{18!scL5OQC:!%MV%!t[%_O<SM`O6!{K4!2413!zI\!8UUL4!6Si&!tj%!7q\&SMb!#eR<QM!4D='!%ec%R!#fvd;@!6Nq+L]Q!8TaU<5Q!$Vh$!8TJ2!#g45!0k9$=!{g/!zN$O2O3e!wt%g03P6SMcQ3<g03PVSMd!#R#$1!&Or'Me!1/v%2uO2SMfO2SMgO2SM!2iy$HQMgQMcg03QhSMiQ!sg&!{D/Q!s[%jO3e!sY'cQCN!s=$Q!s=$O8!|11[!{t$`!{o&k!{o%;!+AL$4!x4&lO2SMmQ;qQ;[QMkQ;\QMlQ;b!zs:!5Wj%!zi&M_O<!z[];c!xUA4YQ4BQ!y~+!y{?m!y{vR!y{1!8S5T<S!y{'B!y{JL!y{0;h!y{&g03S2SMnQMfQ20QMe!y5'!#4y-oO2SMp!sF$!sC&!#>j$qQMeO2SMrQA~!2@^Hg03TM!#3UT!9My+0Q19O1!7?^%!8l_&O6!x,<!{4&fQ1qO3g03U!49C%f!2AG/SMsg03UNSMtQMf!u|$qQMo!s/$sQMh!#67%Mc!s>$f!vZ$8O6SMu!|=,3<QMp!}G&v!|H&cQ!|~1`!|y+w!|y0L!s|%Q!s=$!|y3!#:+,!w4$x!s9$e!}1&y!#9z35!wu$zQ1}Q5o!}A&{O2SM|Q;qQMxQMyQMzQM{!#9pLeQ5o!uz&!t+%}!#9q;!sQ$M}!}|h!#9YFD!#9YHD!~NL|!~Nu<C!~N1!8V'T<n!~N'G!~NI<>!~N1^Q2eO1SM!&-<%eQ!~Q,v!~4+24O2SN0O2SN1!~L/;hO2SN2!{I$r!{I%N3O2SN4QA~!|0$!|E%vQN2QN0QN3!s;$u!|E,N2!|E/N5!|E0N1!sz&6!|E:e!|E'N7!|E1s!sW%!s=$!|E>!sa$8!s9$f!|E%N9!|E42IO2SN:Q1}Q2I!|E%N;O2SN<Q;qQN8QN9QN:QN;!|EMfQ2I!uz&!t+%=!|E<!sQ$N=!|E~!|E1!8W`K!|EJN<!|Eu!$ta'!s/&!s+d7IQ7:!6k9%!s'U!7RK-L]Q!8XOWQ<4Q!#W0F2I!#<n+!s0~!s06O2Q!#3p%L!#3pHMSQ!#F=/R!#3h3N6!#3P'5oO2SN>O2SN?Q!#?6-!~^$@!~l$4!~l&AO2SNB!#3h/N6QN@QN>QNAQMsQN5!#3h,@!#3h/C!#3h0?!sz&D!#3h9f!#3h'E!#3h0w!#3h%E!#3h@|O2SNF!s9$|!#3h%G!#=/4vO2SNHQ1}Q5v!#3h%!~u$JQ;qQNFQNGQNHQNI!#3hL|Q5v!#=/&!t+$K!#3h;!sQ$NK!#3h~!#3h/!8[pK!#3hJJ!#=/uz!~11!8[$T=W!|='Q!#=/It!|=1Q!|=5D!#=#+!y5$LO2SNM!|=0RO2SNN!{A$B!{A&!z3$P!|=1DQNNQNLQNO!|=$C!|=-N!|=0Q!|=1M!sz&R!|=:|!|=+S!|=1y!|=&S!|=A}O2SNT!s9$}!|=&U!|=5{O2SNV!|=${!|=&WO2SNX!|=$TQNUQNVQNW!|=M!sp$!|=&!t+$Y!|=<!sQ$NY!|=~!|=1!8\UK!|=KX!|=u=G!|=1!8[eT=s!|='V!|=I=A!|=1P!|=5R!#9T+vO2SNZO2SN[!|=0QO2SN\!{A$P!{A&]O2SN^!|=1RQN\QNZQN]!|=$Q!|=-\!|=0_!|=1[!sz&`!|=:}!|=+a!|=1{!|=&a!|=A!t'$b!s9$~!|=&c!|=460O2SNdQ1}Q6!0lm$SNeO2SNf!|=$bQNcQNdQNe!|=M~Q60!uz&!t+%g!|=<!sQ$Ng!|=~!|=1!8]:K!|=Kf!|=vc!|=1!8\JT>@!|='[!|=J]!|=1O!|=5`!|=,{O2SNhO2SNi!|=0PO2SNj!{A$^!{A&kO2SNl!|=1`QNjQNhQNk!|=$_!|=-j!|=0m!|=1i!sz&n!|=:~!|=+o!|=1}!|=&o!|=@3!zi$pQ;ZQ30!|=&q!#OU4BO2SN!0S5$B!|=&sO2SNt!|=$pQNqQNrQNs!|=L30Q2B!#OU&!t+$u!|=;!sQ%Nu!|=~!|=1!8U>K!|=Kt!|=u>0!|=1!8TNT>\!|='r!|=Jy!|=1N!|=5n!{}+!#5Y$vO2SNw!|=0!yx$!sj$!|0$O2SNyO2SNz!|=1nQNxQNvQNy!|=$m!|=-x!|=0{!|=1w!sz&|!|=930!|=+}!|=0M0!|=&}!|=@5IO2SN~Q;ZQ5I!|=%O0!#9T4FO2SO1Q1}Q6F!|=%O2O2SO3!|=$~QO0QO1QO2!#t@LIQ6!4G#&!t+%4!|=;!sQ%O4!|=~!|=1!8U{K!|=JO3!|=vL!|=1!8U3T>x!|='w!|=I>F!|=1M!|=5|!#L&+BO2SO5O2SO6!|=0NO2SO7!{A$z!{A%O8O2SO9!|=1|QO7QO5QO8!|=${!|=,O7!|=/O:!|=0O6!sz&;!|=95I!|='O<!|=1!s=%Q!s=$!|=>JO2SO=!|=$J!|=&!:NW46<O2SO?!|=$<!|=&@O2SOAQ;qQO=QO>QO?QO@!|=MJQ6<!|='!t+$B!|=<!sQ$OB!|=~!|=1!8VkK!|=KA!|=vh!|=1!8U{T?E!|='{!|=Jb!|=1L!|=4O;!#9T+FO2SOCO2SOD!|=0MO2SOE!{A$9!{A&!sQ$G!|=0O;QOEQOCQOFQMsQO:!|=-E!|=0H!|=1D!sz&I!|=:J!|=+J!|=14!|=&J!|=AKO2SOK!|=$K!|=&L!|=5!~r$M!|=$N!|=&!s9$O!|=$KQOLQOMQON!|=MKQ6N!|='!sq$P!|=<!sQ$OP!|=~!|=1!8WPK!|=KO!|=u?5!|=0!8V`U?a!|=&!8VN2!|=<~!|=1K!|=5I!|=,<O2SOQO2SOR!|=0LO2SOS!{A$G!{A&TO2SOU!|=1IQOSQOQQOT!|=$H!|=-S!|=0V!|=1R!sz&W!|=:K!|=+X!|=1!#u2%!s=$!|=>!u5$Y!|=$L!|=&Z!|=5SO2SO[!|=$S!|=&\O2SO]!|=$YQOZQO[QO\!|=MLQ6S!|='!t+$^!|=<!sQ$O^!|=~!|=0!8X5L!|=K]!|=vQ!|=1!8WET?}!|='6!|=I?K!|=1H!|=5W!$[$&!|C'NO2SO_O2SO`O2SOa!|H0KO2SOb!{L$U!{L&cO2SOd!|H1WQObQO`QOc!|H$Vg03VnSOeQO_QOb!|V-b!|V'3SOfO8O6!|X1a!t2$!|U:L!|U+g!|U1J!|U&g!|UAMO2SOh!|U$M!|U&i!|U5WO2SOj!|U$W!|U&kO2SOl!|U$hQOiQOjQOk!|UMMQ6W!|U'!t+$m!|U<!sQ$Om!|U~!|U1!8Y2K!|UKl!|Uvm!|U1!8XBT@J!|U';!|UJg!|U1D!|U4!$fu%!|R'SO2SOnO2SOo!sZ$!|v+EQ!|i%pO2SO!&l:$SOrO2SOs!|v0HO2SOt!{j$d!sL&uO2SOv!|v%g03XJSOw!|{$oQOtQOrQOu!|{$eQOnQOt!|s-t!|s-x!u&&OqQ!}k9p!}k+Q!}H%!}L5s!}L?M!}L+y!}L1G!}L&y!}LANO2SOz!}L$N!}L&{!}L5\O2SO|!}L$\!}L&}O2SO~!}L$zQO{QO|QO}!}LMNQ6\!}L'\O2SP0!}L<!sQ$P0!}L~!}L1!8Z~K!}LK~!}Lu@:!}L1!8Z6T@f!}L'@!}LI@4!}L1?!}L8@!}L,WO2SP1O2SP!'XN,M@Q!}`$P3!}`1@!}`%P4O2SP5!}:%P6O2SP7!s3&8O2SP9!}m0DO2SP:!|3$v!sL&;O2SP<!|x&!}h%P2QP:QP8QP;!}h&P1QP!#NL,P:!}h,P=!uF&P7Q!~]'!sn'3QOtQP6!~X'!~:'P5!~:9P4!~:7!~>4P9!~>?N!~>'P>!~>1C!sW%!s=$!~>2M[!~-$O!~-%P!3fF%M]Q1}QC:!}v%P@O2SPAQ;qQM[QP?QM]QP@QM`!};:!}2&!};hMb!{CAMa!|iKP!#W<u@V!|i0!7}{'MaO3!|tU~!|t&!|C%C:!y}%!||FP!||0Lu!||43!%&S,!|u%B!s:0!|u%C!|u0Lv!|u&!|H$E!|B&FO2SP!#NX%PHO2SPI!s3&J!s[&!~2+\O2SPKO2SPLO2SP!$/$0?O2SPN!{:$<!sg&OO2!|$0PJQPNQPLQPO!s;$!|O%IQ!}i3B!}i$H!}i&!}K,G!}K4C!}K$F!}K4E!}K:D!}K<OeQPKQPN!~w-!$0`'3!}m5M!}m?O!}m+P!}m1>!}m&PO3ef1!zlI!$gus!$Mw&SPQ!sVA4!$Mz2SPR!$gp+!tO9!szF!8p#0!$h^%!;&_$4MQ4!1XH&!|h:!1of$!$nl&!7gI'!$h]'f0!32I$SPS!|g/O:i2o2Hi!so$o!s+$5QC!7';$CFQCJg03YeQCFQ9X!#A\0f0O2Q;Zf!#zX$O!2M-&!$iD1Q;^f1O1O3g03Z@QMiQ2vf1O2!%Mm$1000i2p1k!tr$pg03[Q!s_$!8r1$O2O3Q!%A<&\]!s@$f1!8rM%!y;^!wu-PR!$lgB!v{01}f!$iZ$!v{1Q!vs24!vm/!1yB'1uQ1zf:f1g03]jf1QC;Q1xQ4Mf0O5O2i2q2Hr!sZ$q!s+$0!3ei+i2r3Hms!t,$r!s+$ei2s4__rc!s4$!:C1$ri2t4Hinv!s4$t!%H%$n211100001012!s/$!'7;%ei2u3Hf!t@%u!sSEv2H!=Y<$v!sRC!s+$2!sL'0!sL-123!xa$w1e!u-$wi2x4Hso!%G<$xi2y3Hfb!s3$yi2z3Hv!s3%zi2{5Hpin!uy%{i2|4Hsc!#;,$|!s+$=i2}3HfP!tK$}i2~3HfS!s3$~!tX+0!uR:303_H!s3$30!u,7!sS113HFf!sS$1!sSE22_H!sR$2!sR?!x?$332P2!sR$3i343P19!s3$4!u5E53P18!sS$5!t`E62P!sR%6!x6=i374RODFpB2137i384ROD!{J$38i394Hstp!s4$9i3:4Hsda!s4$:i3;3Hdo!s3$;i3<3Ht!xW$3<i3=2H!s2%=i3>4Htt'!s4$>i3?4Hsp!s4%?i3@3Cml!to$@i3A6Celem!{F$3A!v$EB5Cbas!z@$3B!v&EC3Cex!sS$C!sSED3Cst!sS$D!sS=i3E1!v'%E!xE$!2'-$!{y%!;^j%!xwA3E!sL$8i3F5Csta!t@%F!uqEG4Cop!sT%G!uCEH3Chm!sS$H!sSEI3Ch!wY%I!sSEJ3CBC!sS$J!sSEK3CD!}i$3K!zL=!sS'L3CH!sS%L!sSC!s+$9!tNC!s+$:!x;?M1C!w[$Mi3N3_H1!tL$Ni3O2M!tX%O!uZEP2MS!sR$P!t^G!#40D!sL$2!uRH;!sLH<!sLH=!w:?!zv'32i3Q2HD!s2$Q!v:ER4HPB'!sT$R!sTES3HS!sS%S!w{?T3HL!#3U$Ti3U2MF!sY$Ui3V3HAG!s3$V!sf+!|^<W3HR!{-%W!sSC!s+$!#4L'1!sL62!;ip1i3X2H!t+%Xi3Y2F!s2%Y!sD$[i3Z2m!z&%Zi3[4reg!#5X$[o").
Qed.

Goal True. idtac "pro_blk OK". exact I. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma loop2_WI : forall f a nc n,
  gen_codes_loop2 (Datatypes.S f) (WI a) t nc MC n =
    if n <=? MC then
      let len := arr_get DL n in
      if len =? 0 then gen_codes_loop2 f (WI a) t nc MC (n + 1)
      else
        let ncv := arr_get nc len in
        gen_codes_loop2 f (WI (arr_set a n (wrap16 (bi_reverse ncv len)))) t
                        (arr_set nc len (wrap16 (ncv + 1))) MC (n + 1)
    else WI a.
Proof using .
  intros. cbn [gen_codes_loop2]. rewrite bt_Len.
  destruct (n <=? MC); [|reflexivity]. cbv zeta.
  destruct (arr_get DL n =? 0); [reflexivity|]. unfold set_Code. rewrite bt_set_Freq. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NCX_write : forall m nc l v b v',
  NCX m nc -> arr_len nc = 16 -> (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536) ->
  1 <= l <= 15 -> b = SP + 8 + 2 * l -> Z_to_le_bytes 2 v' = Z_to_le_bytes 2 v ->
  NCX (wbytes m (zw b) (Z_to_le_bytes 2 v')) (arr_set nc l (wrap16 v))
  /\ arr_len (arr_set nc l (wrap16 v)) = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get (arr_set nc l (wrap16 v)) i < 65536).
Proof using Hmc Hsp.
  intros m nc l v b v' Hnc Lnc Rnc Hl -> Ev. pose proof Hsp as Hsp'. split; [|split].
  - intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite Lnc.
    destruct (Z.eq_dec l j) as [<-|Hne].
    + replace ((0 <=? l) && (l <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Z.eqb_refl, Ev.
      rewrite <- (SymExec.Z_to_le_bytes_mod 2 v). change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite <- wrap16_mod.
      apply cell_write_same; cbn; lia.
    + replace (l =? j) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact (Hnc j Hj).
  - rewrite arr_len_set. exact Lnc.
  - intros j Hj. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range' | exact (Rnc j Hj)].
Qed.

(* [comment removed for export] *)
Lemma NCX_other : forall m nc (b : Z) bs,
  NCX m nc -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (SP + 40 <= b \/ b + Z.of_nat (length bs) <= SP + 10) ->
  NCX (wbytes m (zw b) bs) nc.
Proof using Hmc Hsp.
  intros m nc b bs Hnc Hb Hbn Hd j Hj. pose proof Hsp as Hsp'.
  apply cell_write_other; try (cbn; lia). exact (Hnc j Hj).
Qed.

Lemma h_blk : forall regs m1 m a nc n,
  GI9 m1 m a nc -> HREGS regs n -> 0 <= n <= MC ->
  let len := arr_get DL n in
  if len =? 0 then
    exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom)
                     (mkst R (if n =? MC then ((waddr! (AddrP.f_build_tree + 0x888)) : word) else ((waddr! (AddrP.f_build_tree + 0x83c)) : word)) m s6p_rom)
      /\ HREGS R (n + 1)
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)
  else
    exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x868)) : word) m' s6p_rom)
      /\ RREGS R n len (arr_get nc len) 0
      /\ GI9 m1 m' a (arr_set nc len (wrap16 (arr_get nc len + 1)))
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hlen Hmc Hsp LDL RDL.
  intros regs m1 m a nc n HG HR0 Hn. pose proof HG as (HC & La & Hnc & Lnc & Rnc). open_ciT HC.
  destruct HR0 as ((P18 & P2 & P11 & P12 & P13) & P10).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  assert (Vn : pb DL n = arr_get DL n) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  pose proof (Hlen n Hn) as Ln. cbv zeta.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. run 20%nat [true; true] NoReads HP9 [S; T; SP; E; MC; MC; 0; 0; 0; 0] a DL HP DP BC.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
    + run 20%nat [true; false] NoReads HP9 [S; T; SP; E; n; MC; 0; 0; 0; 0] a DL HP DP BC.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
  - set (len := arr_get DL n) in *.
    assert (Cl : cell DPImg.psegs m (SP + len * 2 ^ 1 + 8) 2 (arr_get nc len)).
    { replace (SP + len * 2 ^ 1 + 8) with (SP + 8 + 2 * len) by lia. apply Hnc. lia. }
    pose proof (Rnc len ltac:(lia)) as Rl.
    run 30%nat [false] [RVal (EVar 41)] HP9 [S; T; SP; E; n; MC; len; 0; 0; arr_get nc len] a DL HP DP BC.
    nf_in Hms. rewrite !Vn in Hms.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold RREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KOther] |]
    end.
    split; [exact La|].
    apply (NCX_write m nc len (arr_get nc len + 1)); [exact Hnc | exact Lnc | exact Rnc | lia | lia |].
    apply Z_to_le_bytes_eqm. nf. vfix. reflexivity.
Qed.

Goal True. idtac "h_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma r_blk : forall regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> 0 <= code < 65536 -> 0 <= res < 65536 ->
  let v := Z.lor (code mod 2 ^ 1) res in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x868)) : word) m s6p_rom)
                   (mkst R (if len =? 1 then ((waddr! (AddrP.f_build_tree + 0x880)) : word) else ((waddr! (AddrP.f_build_tree + 0x868)) : word)) m s6p_rom)
    /\ (if len =? 1 then WREGS R n v else RREGS R n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  intros regs m n len code res HRg Hn Hl Hc Hr. cbv zeta.
  pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'. pose proof elems_range as He.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'.
  destruct HRg as ((P18 & P2 & P11 & P12 & P13) & P10 & P14 & P17 & P15 & P16).
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - subst len. run 20%nat [false] NoReads RP9 [S; T; SP; E; n; MC; 1; code; res; 0] (arr_make 1 0) DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold WREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
  - run 20%nat [true] NoReads RP9 [S; T; SP; E; n; MC; len; code; res; 0] (arr_make 1 0) DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold RREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
Qed.

Goal True. idtac "r_blk OK". exact I. Qed.

Lemma r_loop : forall k regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> len = Z.of_nat k ->
  0 <= code < 65536 -> 0 <= res < 2 ^ (16 - len) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x868)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x880)) : word) m s6p_rom)
    /\ WREGS R n (brl code res len)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  induction k as [|k IH]; intros regs m n len code res HRg Hn Hl Hk Hc Hr; [lia|].
  assert (Hp : 2 ^ (16 - len) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Hr' : 0 <= res < 65536) by (change 65536 with (2 * 2 ^ 15); lia).
  assert (Hv : 0 <= Z.lor (code mod 2 ^ 1) res < 2 ^ (16 - len)).
  { apply lor_bit_bound; [lia | exact Hr |]. apply (Z.le_lt_trans _ (2 ^ 0)); [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (Hv31 : Z.lor (code mod 2 ^ 1) res < 2 ^ 31).
  { apply (Z.lt_le_trans _ (2 ^ (16 - len))); [lia|]. apply Z.pow_le_mono_r; lia. }
  pose proof (r_blk regs m n len code res HRg Hn Hl Hc Hr') as HB. cbv zeta in HB.
  set (v := Z.lor (code mod 2 ^ 1) res) in *.
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HW1 & Hfr1). rewrite C1. rewrite brl_last by (subst v; lia).
    exists R1. split; [exact Hms1|]. split; [exact HW1 | exact Hfr1].
  - destruct HB as (R1 & Hms1 & HR1 & Hfr1).
    rewrite brl_step by (subst v; lia). fold v.
    destruct (IH R1 m n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1) HR1 Hn ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HW2 & Hfr2).
    { change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    { replace (16 - (len - 1)) with (16 - len + 1) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
    exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HW2|].
    intros r Hr0. rewrite (Hfr2 r Hr0). exact (Hfr1 r Hr0).
Qed.

Goal True. idtac "r_loop OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma w_blk : forall regs m1 m a nc n v,
  GI9 m1 m a nc -> WREGS regs n v -> 0 <= n <= MC -> 0 <= v < 65536 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x880)) : word) m s6p_rom)
                      (mkst R (if n =? MC then ((waddr! (AddrP.f_build_tree + 0x888)) : word) else ((waddr! (AddrP.f_build_tree + 0x83c)) : word)) m' s6p_rom)
    /\ HREGS R (n + 1)
    /\ GI9 m1 m' (arr_set a n (wrap16 v)) nc
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hmc Hsp LDL RDL.
  intros regs m1 m a nc n v HG HW Hn Hv. pose proof HG as (HC & La & Hnc & Lnc & Rnc). open_ciT HC.
  destruct HW as ((P18 & P2 & P11 & P12 & P13) & P10 & P14 & P5).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  destruct (Z.eqb_spec n MC) as [C1|C1].
  - subst n. run 20%nat [true] NoReads WP9 [S; T; SP; E; MC; MC; 0; 0; 0; v] a DL HP DP BC.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc MC] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
  - run 20%nat [false] NoReads WP9 [S; T; SP; E; n; MC; 0; 0; 0; v] a DL HP DP BC.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc n] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
Qed.

Goal True. idtac "w_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).
Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).
Local Ltac frc4 a b c d := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr), (c r Hr); exact (d r Hr).

Lemma loop_run : forall f n regs m1 m a nc,
  GI9 m1 m a nc -> HREGS regs n -> 0 <= n <= MC -> (Z.to_nat (MC - n) < f)%nat ->
  exists R m' a' nc',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x888)) : word) m' s6p_rom)
    /\ gen_codes_loop2 f (WI a) t nc MC n = WI a'
    /\ GI9 m1 m' a' nc'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hlen Hmc Hsp LDL RDL.
  induction f as [|f IH]; intros n regs m1 m a nc HG HRn Hn Hf; [lia|].
  rewrite loop2_WI. replace (n <=? MC) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  pose proof (h_blk regs m1 m a nc n HG HRn Hn) as HB. cbv zeta in HB.
  pose proof (Hlen n Hn) as Ln.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HH1 & Hfr1).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R1, m, a, nc. split; [exact Hms1|]. split; [reflexivity|]. split; [exact HG | exact Hfr1].
    + destruct (IH (n + 1) R1 m1 m a nc HG HH1 ltac:(lia) ltac:(lia)) as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
      exists R2, m2, a2, nc2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact E2|]. split; [exact HG2 | frc2 Hfr2 Hfr1].
  - destruct HB as (R1 & m1' & Hms1 & HR1 & HG1 & Hfr1).
    set (len := arr_get DL n) in *.
    pose proof HG as (_ & _ & _ & Lnc & Rnc).
    pose proof (Rnc len ltac:(lia)) as Hncv.
    destruct (r_loop (Z.to_nat len) R1 m1' n len (arr_get nc len) 0 HR1 Hn ltac:(lia) ltac:(lia) Hncv
                ltac:(split; [lia | apply Z.pow_pos_nonneg; lia])) as (R2 & Hms2 & HW2 & Hfr2).
    assert (Hbr : 0 <= brl (arr_get nc len) 0 len < 65536).
    { pose proof (brl_bound (Z.to_nat len) (arr_get nc len) 0) as B. cbv zeta in B.
      rewrite Z2Nat.id in B by lia. change (2 ^ 16) with 65536 in B.
      apply B; [lia | lia |]. split; [lia|]. apply Z.pow_pos_nonneg; lia. }
    rewrite <- bi_reverse_brl in HW2, Hbr by lia.
    destruct (w_blk R2 m1 m1' a _ n _ HG1 HW2 Hn Hbr) as (R3 & m3 & Hms3 & HH3 & HG3 & Hfr3).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R3, m3, (arr_set a MC (wrap16 (bi_reverse (arr_get nc len) len))), (arr_set nc len (wrap16 (arr_get nc len + 1))).
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [reflexivity|]. split; [exact HG3 | frc3 Hfr3 Hfr2 Hfr1].
    + destruct (IH (n + 1) R3 m1 m3 _ _ HG3 HH3 ltac:(lia) ltac:(lia)) as (R4 & m4 & a4 & nc4 & Hms4 & E4 & HG4 & Hfr4).
      exists R4, m4, a4, nc4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact E4|]. split; [exact HG4 | frc4 Hfr4 Hfr3 Hfr2 Hfr1].
Qed.

Goal True. idtac "loop_run OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma i_phase : forall regs m1 m FC,
  CI m1 m (WI FC) -> GCREGS regs ->
  exists R m' FC',
    gen_codes (WI FC) t MC = WI FC'
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x728)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x888)) : word) m' s6p_rom)
    /\ CI m1 m' (WI FC')
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hlen Hmc Hsp LDL RBC RDL.
  intros regs m1 m FC HC HR0.
  assert (LFC : arr_len FC = tsize t).
  { destruct HC as (HB & _). destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & HTL & _).
    pose proof (tree_lens_fc _ t HTL) as L. rewrite bt_tree_fc in L. exact L. }
  destruct (pro_blk regs m1 m FC HC LFC HR0) as (R1 & m' & Hms1 & HH1 & HG1 & Hfr1).
  destruct (loop_run (Datatypes.S (Z.to_nat MC)) 0 R1 m1 m' FC (NC BC) HG1 HH1 ltac:(lia) ltac:(lia))
    as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
  exists R2, m2, a2.
  split.
  { unfold gen_codes. rewrite bt_bl_count. fold (NC BC).
    replace (Z.to_nat (MC + 1)) with (Datatypes.S (Z.to_nat MC)) by lia. exact E2. }
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact (proj1 HG2)|].
  split; [rewrite (Hfr2 2%bv eq_refl); destruct HH1 as ((_ & P2 & _) & _); exact P2|].
  frc2 Hfr2 Hfr1.
Qed.

Goal True. idtac "i_phase OK". exact I. Qed.

End PhaseI.
End Walk.
End FXG.
