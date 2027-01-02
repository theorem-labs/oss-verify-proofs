(*                   (zlib 1.4): the P twin of flush's 1.4                  (                                ) on the dsl plain 1.4 image, by        's route:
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_3p BuildTree6_4p BuildTree6_5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_6p () := KReplay.lz_vm "#$|^C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!vD=Z!t@^4D17b3D6P=BuildTree6_1p2CI!u;l>!t$+M!uJ$bt_upd!xd>Z02!w&25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!s{@1!w]s7arr_get!t`>t!u?82eq!y;u!t\$lenC9!s~Z2E16MemRel4cell!yia2DP5DPImg5psegs!vA<3subK!|_;3nat!}n/!sE71!t%=add!{~q5p5FREGS!w%_7BitsLib2BR!tke:TreesRod6pAtrees_rod_clear6p!xwf9!s7$_out!#3gsGB!tnf6mapped!|s:x00I8!t2Z6CatSim6msteps00C!so[8PropExec4mkstK!#9UC1K!uC74True!#4p]!wL+6Segs6p7s6p_rom!#43wsetC=!yEo6p3FXG4Walk7PhaseFG2FX!wYfgetr!zE_:SymEx2Expr2zw!#>W;4bool00!t8_9!t8%Tac6reg_in!}Gs5CLOBIK!u9A2!#5Pf3BRH!sn_8DSLayout8dsl_SIZE!#8Q<pow!t9h=p_pending_buf!#3v8or!xQa!#5&%;sub_franges!w5g6BR_out!u}h;dsl_scalars!swh:dsl_arrays!#49k9!#EA'9tree_len!t{i9dsl!xu$AC!#Eu7notK!#J:B!|P`<!}h+Lib9BRT_cells!z3f5!so%!wIu4toff!s~v5tsize!vkl7dsc_off!swl8BRT_descI!urk<DeflateState7!{@$id!#Jem!vz,:toff_!w#%!#6X;mulC!uQx8sd_elem!}ja!#G?&3SDA!#H6o3R6pK!xB~id!#D192eq01!tH~_id02!t-~_id03!#6778eq_ind_r!x`h;sdesc_!#5#`!xh79trod_ok!#Mp`!zX-TP!soiEXP!}Ay=sd_extra_base!t2}max_length!#FTr;elems_range!t&ttsize!#4Z%!t&s!#:-%_val!t&s9SDA!v0y9STP!t$&!{?g@!#U4$_rod_apar!#_O<>pow_pos_nonnegI!#SI<!#au<:pow!sf&!#Lt<list01I4!sj&9micromega:ZM!s1';!t#%!ul$!#gT=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#c-<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#U&A1!sxA=!sx0C!zN<4find!vDE!vgF7!#3Cg5tr_lo!sqlhi!sqh8tr_sdesc!u}E4C!#ab?4BvWf!#@njApi6p:call_frameC<!#8gn!#`M,8ml!#8o%!t0{:base!t2~!u<$EXP_spa!#pz_7TreeMem6hv_get!#46H5!t@g2hv!~r,5Lists7ListDef6Forall02I!#VR^!#c2$8sidecond!#^Ua!st'c_deno!#]__!#dt+3mkEC!#5o:3app!#>BA2!tUi6NoVal!#Dms3stF!vFjF0'K!xzo5!st_!#k6,4e!#<c$!sto>!stp1!vVp3!stf6region!tha!u^43!stp9!#32_!#cT$<cell_read_a!#6WI!$#,<6modulo!sF=of_na!#Kb<9mod_small!#t_d3rd!#9j_!#t^-ed!#h{C1!$7,:?!s<26BvBase=bytes_le_to_Z!#:If7hv!x6$!#M<?!#I]E5!sg@3!#HiE6!xO<7add_0_rK!#Gn?!#O|/2!zSD5Psatz06!sOK!sxL5!sOK7!uFN1!s{K4!wq>3Pol!$<y>1Z03!#@FB1!#?Pe9scs!#?Qn=!tj%_of_rev!#fZ73and!u2a!t=,7pins_ok!#T]<prod00I!#7\n0K!t<A1!#BJ+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#nj<;le_preorder!v4<:comparison!uD>!sL/2!#70jvv!xhi8vb_goals!u[<3nat!#s9m;LmatchModel8pb!#a1d!#8E&8hv!#c$a!ty@wb!#P/~alkA!#jT$view_bound'!#IXr8stree_dl!zCj3vf!#4-i8f!zD&!#4}irg!su$I!#F}l!#QEf7flat_ok!#PR<snd!t6f6sok!t5@fst!#C+J>Riscv!sE+8store_ok!woi>symex_!s{+!#>#4;Zify!#8<+w_iff_rev!#ku2Peano2le!#h`7!sk/5mkrel!#8F24Znat5Nat2Z6inj_le!#_0@;bv_unsigned!t?B7!u+&!sMB9and_morph!#{68!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#LT<to_nat!u$Ceq!v=$!#3Oh!~X&!#3Oi;!z^&ound!#8G{5stC!#~^`!#[b/Dirs!#UNe9sym_state01!#6Ffsentry00K!srm!tfg!u]-!#81f3run!z9j!uZ$!ti%!#7p;6!$%8$!$`6=N00!#4x@5bv_eq!#:|fregs!#8ha!xO+_reg!#>Kjchanged!stjsr_pi!$Cc`!u\&5sr_i!#>-ginv!w?i4s_pc!snf9mem!#Rmd!vF+_log!#^G[7CatExec6wbytes!#]5RZ_to_le_!sc&!#=156!$9A$!u`_!$CM/<BRT_heap_max!s|l8!s|'!$>#9x!#VJ`!$O`&7BR_eqst!#NCk!$l81<!$l8$_cong!$=RhB!$cK1_w!s~`7RomRead<wr_ok_!z3&!swf:!sw%refl!{rdD!#9-$_!{C1!}a_!#jc$@!s7$_out!uof!sz'!$WB,_here!#bBM3!vH]StoreOk<!u>%_grows!$Dx;tra!#8ag6s!$r;$!vTfcell_write_other!#;Eh:!$a?$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation slen := (BuildTree6_2p.slen t).
Local Abbreviation FREGS := (BuildTree6_5p.FREGS S sp t).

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
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FB6p : list (nat * Z) :=
  [(0%nat, 65536); (1%nat, 65536); (2%nat, 573); (3%nat, 256); (4%nat, 65536); (5%nat, 16); (6%nat, 65536)].

Definition stC6p : cfg :=
  CFG FB6p [] [EVar 1%nat] [AddrP.f_memset; (addr! (AddrP.f_build_tree + 0x510)); (addr! (AddrP.f_build_tree + 0x584)); (addr! (AddrP.f_build_tree + 0x5b0)); (addr! (AddrP.f_build_tree + 0x630)); (addr! (AddrP.f_build_tree + 0x728))]
      [AV (EAdd (EVar 32) (EShl (EVar 38) 2)) 3008 4 2 (EVar 38);
       AV (EAdd (EVar 32) (EShl (EVar 36) 2)) 3008 4 2 (EVar 36);
       AV (EAdd (EVar 33) (EShl (EApp1 2 (EVar 38)) 2)) 2 2 1 (EApp1 2 (EVar 38));
       AV (EAdd (EVar 33) (EShl (EApp1 2 (EVar 36)) 2)) 2 2 1 (EApp1 2 (EVar 36));
       AV (EAdd (EVar 33) (EShl (EApp1 1 (EApp1 2 (EVar 36))) 2)) 2 2 1 (EApp1 1 (EApp1 2 (EVar 36)));
       AV (EAdd (EVar 33) (EShl (EVar 48) 2)) 0 2 0 (EVar 48);
       AV (EAdd (EVar 50) (EShl (EVar 49) 1)) 0 2 4 (EVar 49);
       AV (EAdd (EVar 45) (EShl (EVar 48) 2)) 2 2 6 (EVar 48)].

Definition VB6p : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 600); (39%nat, 16); (40%nat, 300); (41%nat, 600); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 63); (45%nat, 2 ^ 63); (46%nat, 3000); (47%nat, 2 ^ 63); (48%nat, 600); (49%nat, 16);
   (50%nat, 2 ^ 63); (51%nat, 65536)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC6p VB6p fuel dirs rds pins pv FC DL HP DP BC.

Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).

(* [comment removed for export] *)
Lemma ml_range : 7 <= ML <= 15.
Proof using . destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.
(* [comment removed for export] *)
Lemma base_range : 0 <= BASE < 300 /\ BASE < E.
Proof using . pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LITERALS, LENGTH_CODES in *; lia. Qed.
Lemma EXP_span : AddrP.d__dist_code <= EXP t /\ EXP t + 4 * (E - BASE) <= (addr! (AddrP.d_base_dist + AddrP.dz_base_dist)).
Proof using .
  destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia.
Qed.

(* [comment removed for export] *)
Lemma extra_view_bound : forall x, 0 <= stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) 5%nat x < 16.
Proof.
  intros x. cbn [BuildTree6_1p.stF]. destruct t; cbn [sd_extra_bits].
  - pose proof (extra_lbits_bound x). rewrite Z.mod_small; lia.
  - pose proof (extra_dbits_bound x). rewrite Z.mod_small; lia.
  - pose proof (extra_blbits_bound x). rewrite Z.mod_small; lia.
Qed.
Lemma extra_view_bound' : forall FC DL HP DP BC x, 0 <= stF FC DL HP DP BC 5%nat x < 16.
Proof. intros. apply extra_view_bound. Qed.

(* [comment removed for export] *)
Lemma extra_read : forall m i a, trees_rod_clear6p m -> 0 <= i < E - BASE -> a = EXP t + i * 2 ^ 2 ->
  exists bs, rdn DPImg.psegs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = arr_get (sd_extra_bits t) i mod 2 ^ 32.
Proof using .
  intros m i a HRC Hi ->.
  destruct t; cbn [TreesRod.EXP sd_extra_bits sd_elems sd_extra_base] in *; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES in *.
  - pose proof (extra_lbits_bound i). rewrite Z.mod_small by lia. apply (extra_lbits_read R6p _ m trod_ok6p HRC i); cbn; lia.
  - pose proof (extra_dbits_bound i). rewrite Z.mod_small by lia. apply (extra_dbits_read R6p _ m trod_ok6p HRC i); cbn; lia.
  - pose proof (extra_blbits_bound i). rewrite Z.mod_small by lia. apply (extra_blbits_read R6p _ m trod_ok6p HRC i); cbn; lia.
Qed.

Lemma ret_ok_lit : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof using . intros z Hz He. apply ret_ok_even. rewrite u_zw_small by exact Hz. exact He. Qed.

(* [comment removed for export] *)
Lemma wrap16_sx_addk : forall a k, wrap16 (szwrap 16 a + k) = wrap16 (a + k).
Proof using .
  intros a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Section PhaseFG.
Variables (FC HP : arr) (DP : arr) (MC K : Z).
(* [comment removed for export] *)
Local Abbreviation W4 DL BC OL SL := (U FC DL HP 1 (K - 1) DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 1 <= K <= 573.
(* [comment removed for export] *)
Hypothesis PQH : forall h, K <= h < 573 -> 0 <= arr_get HP h < tsize t.

(* [comment removed for export] *)
Definition GB6p (R : bvmap 5 word) : Prop :=
  getr R 23 = zw T /\ getr R 24 = zw MC /\ getr R 26 = zw (STP t) /\ getr R 27 = zw (EXP t)
  /\ getr R 21 = zw BASE /\ getr R 25 = zw ML /\ getr R 8 = zw (S + 2976) /\ getr R 20 = zw (S + 5300)
  /\ getr R 9 = zw S /\ getr R 22 = zw (S + 3008) /\ getr R 19 = zw MC /\ getr R 18 = zw T /\ getr R 2 = zw SP.
Definition GP6p : list (Z * expr) :=
  [(23, EVar 33); (24, EVar 37); (26, EVar 45); (27, EVar 44); (21, EVar 40); (25, EVar 39); (8, EVar 50);
   (20, EAdd (EVar 32) (ELit 5300)); (9, EVar 32); (22, EAdd (EVar 32) (ELit 3008)); (19, EVar 37); (18, EVar 33); (2, EVar 34)].

(* [comment removed for export] *)
Definition GS (R : bvmap 5 word) (h ovf : Z) : Prop :=
  GB6p R /\ getr R 10 = zw ovf /\ getr R 12 = zw (2 ^ 32 - 1) /\ getr R 13 = zw (h + 1)
  /\ getr R 14 = zw (S + h * 4 + 3008) /\ getr R 15 = zw 573 /\ getr R 11 = zw 2976.
Definition GSP : list (Z * expr) :=
  GP6p ++ [(10, EVar 41); (12, ELit 4294967295); (13, EAdd (EVar 36) (ELit 1));
          (14, EAdd (EAdd (EVar 32) (EShl (EVar 36) 2)) (ELit 3008)); (15, ELit 573); (11, ELit 2976)].
(* [comment removed for export] *)
Definition GSA (R : bvmap 5 word) (h ovf n bits ld : Z) : Prop :=
  GS R h ovf /\ getr R 7 = zw n /\ getr R 5 = zw (T + n * 4) /\ getr R 17 = zw (n * 4) /\ getr R 6 = zw bits
  /\ getr R 16 = zw ld.
Definition GSAP : list (Z * expr) :=
  GSP ++ [(7, EVar 48); (5, EAdd (EVar 33) (EShl (EVar 48) 2)); (17, EShl (EVar 48) 2); (6, EVar 49); (16, EVar 51)].

(* [comment removed for export] *)
Definition GI (m1 m : word -> option byte) (DL BC : arr) (OL SL : Z) : Prop :=
  CI m1 m (W4 DL BC OL SL)
  /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) /\ arr_len DL = tsize t
  /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) /\ arr_len BC = 16
  /\ 0 <= OL < 2 ^ 64 /\ 0 <= SL < 2 ^ 64
  /\ cell DPImg.psegs m SP 8 (S + 2047).

Local Ltac side6p :=
  try solve [ intros; apply extra_view_bound' ].

(* [comment removed for export] *)
Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.
(* [comment removed for export] *)
Local Ltac ag_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
      match goal with
      | H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
          eapply (fc_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 4 4%nat ?len (arr_get tt) |- _ =>
          eapply (u32_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 1 1%nat ?len (arr_get tt) |- _ =>
          eapply (bytes_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 2 2%nat ?len (arr_get tt) |- _ =>
          eapply (u16_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | change (2 ^ 1) with 2; lia | reflexivity]
      end
  end.

Ltac side_closer ::=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; vfix; first [ symex_read_auto | ag_read ]
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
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

Local Ltac blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
                                   | split; [ rod_tower HRC MS MP MF
                                            | split; [ ag_tower HAG
                                                     | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                       repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                          | ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6_1p.stF] in T in symex_recast H T'.

(* [comment removed for export] *)
Local Ltac splitand H :=
  lazymatch type of H with
  | _ /\ _ => let H1 := fresh "X" in let H2 := fresh "X" in destruct H as [H1 H2]; splitand H1; splitand H2
  | _ => idtac
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FX (R : bvmap 5 word) : Prop := GB6p R /\ getr R 10 = zw (S + 2976).

Lemma f1_blk : forall regs m1 m DL HP0 BC OL SL,
  CI m1 m (U FC DL HP0 1 K DP BC OL SL MC) -> 0 <= arr_get HP0 1 < 573 -> arr_len HP0 = 573 ->
  cell DPImg.psegs m SP 8 (S + 2047) ->
  FREGS MC regs ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x4c8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memset) : word) m' s6p_rom)
    /\ CI m1 m' (U FC DL (arr_set HP0 (K - 1) (arr_get HP0 1)) 1 (K - 1) DP BC OL SL MC)
    /\ (FX R /\ getr R 11 = zw 0 /\ getr R 12 = zw 32 /\ getr R 1 = zw (addr! (AddrP.f_build_tree + 0x510)))
    /\ cell DPImg.psegs m' SP 8 (S + 2047)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_6p ()) [] "#3R7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ!s%$g005BS1DQ1Dg005`S1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf6f5g0073S1Fp,2dsp,1tp,2FCf4f3g008RS1G!u4$p,1Kp,2DPf2f1f0p,2MCO<O9g0090S1Hg009KS1Ig009gS1Jg00:ES1KQ1Df4Q!sk&O3S1LO2g00;]S1MQ1L!s@$1!vA$1!s%-!ug$!s$%S1N!s,%OO2!sa$<9S1P!uY%<SS1QQ1Df5O2Q1OO3g00=kS1Rg00?3S1Sf8g00@@S1T!uf$!t<$!w]/1Q!wY%UO1S1VO1S1W!tD'XO2S1Yg00@]S1ZQ!s%7g00A<S1[!sW%\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bg00A[S1cp,1S!ul'!s%>!yG&dO1S1e!s2%f!v3,O1O2S1gO5g00B8S1h!xK%2sp!x0&MCf;O5Q!w^$CNS1iQ!tD&!uq/!s+/!s%2!sM/!tY&jO1S1kO1S1l!tW/S1m!tf0!s9$n!t:7!s/%mO1S1o!sW3p!tk:!sO4q!{8<f:Q!{+49f8Q!{#47f6f5!{#';!vB%DUS1rf:O1!s5%F4S1sg00GA!vw+O2S1tf;f:!y|$HTS1uf:Q1YQ1XO3!zY&I^S1vQ1>!s%$vQ!}Y$!sw%J8S1wQ1Sg00KAS1xp,2fxf?g00LHS1yQ1<!uw4!wL/!wj5!zp$zO1S1{!v=/|!vN1O1S1}g00LkS1~O3S20f=g00MGS21O5Q!tV'1Q!tQ3!xw21!wb4lO1S22!t<3!tF-23Q!tA%4f0Q21O5S25O3Q1HQ!#4DC>f0!x95<g00NXS26Q1Df;Q1Tp,1K!#3_'2S27Q!#3t$;!#3t+O!#4$'Q27!xk%:f9f8!#4l'!t]$Hg00P0S28f1!xn$Q1P!#7&$QTS29!v;&5!}j'4O1S2:O1S2;!uW&<!xj$R[S2=Q1JO1!u\&PQ1=Q!sf2kO1!s[&>O2Q2=!s;$!ss$?O1S2@O3!s^93!s^+A!s^,2!y77!xo52BO1S2C!zc%O2S2D!tm$RQ1Sf0!{#$bQ1gO5S2EQ16Q15O1S2FQ1Pg00SeS2Gg00TES2Hf0g00URS2I!ug$VhS2JO3S2K!u&,3f!wQ$LQ29fAf1O2O3!#:M$i201rpB1120!tU%O2i212m'pB0121O2i221R!s3$2O2f4Q!#4`%nQ1pQ!~S?<!y@5;f:!~S59f8f7!~S/Q1rf=!x^&sQ1tf>f=O3Q1uf=!~4/!sP&>!sP/?f>!sP%>!sP,Q!~W7Q!~R$!|u+CQ20fA!{s$Q!{sLB!{s7@Q!{n%?Q!{]+?!{]@>f=f<!{]0!xu%2EQ2FQ!x1,!x$$E!x$/!w{1!wu'!wp+0Q1rf@!v</BfA!v<%A!v</!sD'CfB!sD%B!sD'!vXGGQ20fE!vXRF!vX7D!vX&C!vX,C!vX@BfAf@!vXKI!vXQ!v0$EfD!v0%E!v0'p,3HLbg00WH!uY%!uR/O4!us$HQ1IQ1Jp,1SO2S2M!s5$cp,1Sg00XPS2NO2S2Og00Y^S2P!#37&!#=b$2Q!s6$fO1S2RO2S2S!~x%T!t%/g00Z;S2Up,1pO1O2!t0%Q!s7'!t\&2S2VQ!sf'W!#6K$[NS2XQ1IQ2OQ!sf12V!u#%O2S2Y!sS&hS2Zp,1FQ!#AR,!#5''4O1S2[O1S2\!u0%]O2!sH$8O1S2^!xx%!sf>!#<911Q!#7a$_O1S2`O1S2aO1S2b!t&%c!#64'2Q2Q!t&A1Q!sU01G!#Dx$2dO3!sZ'!vH2!#6~'eO2S2fO2S2g!{bGLQ20fJ!{bRK!{b7I!{b&H!{b,H!{b@GfFfE!{bKN!{bP2TQ2g!sr$WQ2f!u~GPQ20fN!u~RO!u~7M!u~&L!u~,L!u~@KfJfI!u~KR!u~Q!uu%HQ2YQ2e!u~GTQ20fR!u~RS!u~7Q!u~&P!u~,P!u~@OfNfM!u~KV!u~QYQ2eg00]7!#>6HS!uE5RfQ!u$'!#>6+!u'$!u%&S2hfFO<!#3~$^BS2!#?J/fS!t1'Q2hO8!sL%_SS2jQ1S!sC%Q2hO4!s?%`cS2kQ2h!#JP&b@S2l!sO'p!sO'Q1s!u9-fS!wt&u!su'N!s7,!#353!#EZ$cOS2m!vv$A!sl'0O1g00chS2nQ1@O1S2oO3O1S2pQ!sQ'fUf1O1Q!s?%!#B`&31x!wM$!#47%!s$'!x/$!v$1T!v$+!w'4SfR!w'5QfPfO!w'+q!v[$Q!vV%!sq$Q2q!v,%2kQ2q!#>k$!vL%T!vL%q!vL7T!v;+T!vL3T!vL7Q!uw/V!uw4!ur5!||GYQ20fW!||RX!||7V!||&U!||,U!||@TfSfR!||K[!||Q!x^1V!x^=UfT!x^5SfRfQ!th'!x[-W!#;k$!up4!u_,!sj,!uT/S2r!y6,r!y6/W!y6%r!y67W!x}+W!y63W!y6DY!y6H!uO'X!uO9WfV!uO5UfTfS!uO+s!uO,s!uO/X!uO%s!uO7X!u>+X!uO3X!uODZ!uOD!{]G]Q20f[!{]R\!{]7Z!{]&Y!{],Y!{]@XfWfV!{]K_!{]Q!x;$Z!x;9YfX!x;5WfVfU!t['!x8'!uZ5!uI,!sa,!u>/S2t!xk/[!xk%t!xk7[!xZ+[!xk3[!xkD]!xkF!u99[fZ!u95YfXfW!u9+u!u9/\!u9%u!u97\!u$+\!u93\!u9D^!u9B!z|GaQ20f_!z|R`!z|7^!z|&]!z|,]!z|@\f[fZ!z|Kc!z|Q!w}6]f\!w}5[fZfY!tR'!wz-_!#818^!uI,!sj,!u>0!xR6_!xA+_!xR3_!xRDa!xRD!u%'`!u%9_f^!u%5]f\f[!u%>`!tp+`!u%3`!u%Db!u%@!zSGeQ20fc!zSRd!zS7b!zS&a!zS,a!zS@`f_f^!zSKg!zSQ!wm$b!wm9af`!wm5_f^f]!wm>c!w\+c!wm3c!wmDe!wmB!t;3d!t&+d!t;3d!t;Df!t;>!y$GiQ20fg!y$Rh!y$7f!y$&e!y$,e!y$@dfcfb!y$Kk!#]lQ!w#/f!vn+g!w#3g!w#Di!w#@!sk$h!s|3h!s|Dj!s|<!w{GmQ20fk!w{Rl!w{7j!w{&i!w{,i!w{@hfgff!w{Ko!w{Qufj!vh3k!vhDm!vh>!si$l!siDn!si:!wQGqQ20fo!wQRp!wQ7n!wQ&m!wQ,m!wQ@lfkfj!wQKs!wQSn!vUDq!vU:g00dJ!#Y8G!ux+fp!uz%ofn!#7S4mflfk!u^$fcOG!#X9$e]S2vQ1Sfp!#h@+ffS2wp,1t!#w2$xQ2dQ1\g00h>S2y!s?%!vw%!t;$O2S2zO7!vP$!sq+Q2xQ2QO2S2{!se%Q!s`1foO2S2|!s]3!zu$1!#uf4!#e{$_!#uf4}O2S2~!t1$^Q1O!t'&nO2S30!t'B!$%Y11Q!#he$!s~$3!s'$!#{Y'S33O2S3!yQ,1ZQ1[O1!t@+!w#$O2S35!uHK1Q2`O1S36O1S37!uI-38O2S39Q2QQ1!#D>$9O1S3:!{1'O2!t1%!#xC$!uN92Q3!vD/3;O2S3<!vA$!{n&5!si@2Q!ur/=O2S3>Q1^p,1K!s`D!vp+2a!se%?!tX,O2S3@Q1bfl!smE!s%$!#l<$!se/AQ1bfkO5!sb-!zx,iWS3B!zx+3CQ2^O2S3D!u2$2MCO5!}b'!s$,!wu,qQ!{R'!zk,!{@1qQ!{5;p!w]'!sO+!zS-!{N1qQ!y_9!yR1qQ!xr+3:Q!{3'!uk%qQ!x;<qQ!wp8qQ!w>%m!s;2A!wS+!s8'!vJ>!#7mFvQ20ft!#7mQu!#7m6s!#7m%r!#7m+r!#7m?qfpfo!#7mJx!#G?P!wY$s!y6Dt!y6<sO2S3E!sR2!#4f3rO2S3F!sL1!yCGt!yC0!sr%q!#3/0t!yJ=t!yJ9t!yJ&p!s;2!yJ$o!yJ+t!yJB!tr'u!v:<t!|J1u!v70!vS1u!v,Hu!|J1F!u~/u!u~=u!u~9u!u~&q!s;2A!v;+!s8'!u~<!|HGzQ20fx!|HRy!|H7w!|H&v!|H,v!|H@uftfs!|HK|!|HVw!xj<vO2S3G!x'/x!xm1!sB2!xmGx!{t6u!{t1x!xt=x!xt9x!xt&t!s;2!xt$s!xt+x!xt@!tp'y!~Z6w!{l1y!uaHy!{P1G!uZ/y!uZ=y!uZ9y!uZ&u!s;2A!uo+!s8'!uZ:!{NG~Q20f|!{NR}!{N7{!{N&z!{N,z!{N@yfxfw!{NJp+01A!{QV{!xI6yO2S3H!w~/|!xLH|!xL1H!xL/|!xL=|!xL9|!xL&x!s;2!xL$w!xL+|!xL>!tg'}!u5H}!}>6z!}>1}!u<=}!u<9}!u<&y!s;2A!uQ+!s8'!u<8!z`Fp+01CQ20!xp$!zfQp+01!$=:6p+01!$==&~!zl,~!zl@}f|f{!zlNE!zlU!tf%!x:F!v&%!x=5}!x=0!sL&!x@:!sD&!xC6!s@&!xF$|!s>5!xI${!xI'!s;&!xL:!t~-B!t~6~!t~4B!t~@B!t~<B!t~&}!s>5A!u>+!s;-!t~6!zJJG!zJ&E!zJUF!zJ:!$A/%p!{P%!zM&!s4%!zP>!u@$!wE$p+01@!zYNI!zYYD!x05!tM$!x34E!x3@E!x3<E!x3%!s{%!sA4A!sA&@!x9/E!x9:!sa-F!t\@F!t\<F!t\,B!sA5A!tw/!s>-!t\4!ymJK!ym&I!ymUJ!ym:H!ym,G!ym0G!ymCF!vy$p+01D!ymNM!#_rP!vS'H!wf@I!wf<I!wf,E!sA5!wf'D!wf/I!wf8!s_-J!t<<J!t<,F!sA5A!tW/!s>-!t<2!xzJO!xz&M!xzUN!xz:L!xz,K!xz0K!xzCJ!vW$p+01H!xzNQ!xzYL!wF<M!wF,I!sA5!wF'H!wF/M!wF6!s]-N!sx,J!sx2N!sx,I!sx/N!sx2!x>JS!x>&Q!x>UR!x>:P!x>,O!x>0O!x>CN!v9$p+01L!x>NU!x>YP!w&,L!w&2Q!w&,L!w&/Q!w&4!s[-R!s[,M!s[/R!s[0!w]JW!w]&U!w]UV!w]:T!w],S!w]0S!w]CR!ur$!vR$!w]NY!w]YT!ve,O!ve/U!ve0g00jh!#oWP!v:$!v++U!t:%!ud&!#o`'!v-$!uj-,2M!sU$IOG!x[0VQ3CQ1bQ2x!tr/VQ1cQ3CQ3:O2S3IQ1bg00l:S3JQ1Dp,1t!t}+i241tn0112400030!s#$S3K!yl4W!t78WQ!t+$Q3K!yhL\!yh&Z!yhU[!yh:Y!yh,X!yh0X!yhCW!vL$p!wN$!yhM^!yhYY!va8Z!va-!wa$3JQ3Jg00mZS3Lf0O!$bz$I!u5$!#p=,11Q1jO1S3MO1S3N!#ob+OQ2wf0!$Zu$H!$^4&w!$N5%o8S3PQ2dQ2y!sJ%O2!t#-!$\]-!#ow$:O1S3Q!#o8/!t3$R!t+,!vt'!sw&Q1I!s2&Q!${:$!t2%D!sU'Jf0O2S3SQ1Mf0Q2yf2!tU'!sF&!x,&,2FCf1O3S3TO2Q1MQ3T!tx1!s%8;!tm%U!u$5VO1S3WO2O2S3X!x%%i251i!x-$5!xQ$DQ1QQ!#xq+3Y!tm'3!tk+!y<%2S3ZQ1!$VI$g00oUS3[f3!u>'!ua&p,1Kf0!u2$f0!v&$S3\O2S3]!ua5HP!ua%^O2S3_!ud$^Q2yf6!sz%!t}'61h!t}$6!$mvJp+01b!|B'f5!|@+ap+01`!#3|7_!{H$p+01!$5<';Q!$}8,f6!#4;'eO5!$NI1p+01d!tQ'!tF+7!tF+c!t_&!tF6!ta%!tP%!tF&8!$Fp$!t9$!#vl$!sw&8!sw+d!s|$!sw8b!s|-!sw&4!$?k,f9!sk+e!sp$!sk8c!sp-!sk&1!#OT+g!#xU&2wf:!$eN$!#gX%f:!#px&!sS+h!#xF+Q2wf;!$e~&!s[-;!#h3&!t'$!#PB$!#3-&i!se-3Bf<!se%^O2!#=j-!sS'j!sP-=!}L%b!tJ-!s9$!sV/k!t'1>!sY$3:!s^%3JQ1Df>!xS+!#8}2O!|L&g0114S3`g012=S3af?O2!sc&?!sc=3i273Csd!{?$7i284Cdyn!s4$8i293Cmc!s3$9i2:3CDL!s3$:i2;3CFC!s3$;i2<3HT!s@%<i2=3Ha!$wS$=i2>3Hs!sg%>i2?2HF!s2$?i2@2HB!s2$@i2A3PQH!s3$Ai2B3H!tA&Bi2C3L!t4&Ci2D3R!s3&Di2E3HttpB212Ef0Q3Lg013NS3b!#7V'3OQ2wQ3b!#702!s9$Q!#7+&!sG&O2Q!#6R7!sf+I!s3'!#6T4!#6J+!ss-X!#:<,!#54&3Y!sJ+3!s_$!#4s'Q3[!sb,1DQ!#4R$!#48,!sD+!s}-!#44Oa!}-'Q3b!}/+!~M%!}/8!#40%+01\!#457!sm%!#46$d!#467c!#462!tH/!~1%!tH8!#42%!tR$!#474d!#47-!sx/!#51P!#48-!sl/!#4~P!#49,f!~=,!wr&S3c!#3`'!yP%!#4>0gQ1cQ3c!#410!yy&!#42&fO2S3d!#45-!#4t-3B!t9+e!#49;iQ3eQ1bQ3c!#4O2Q3e!#3j'1nO5g014nS3f!{=$n!#Az%7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!}g%!}e%5HS3g!}e3g!}e5g!}e0g!}eAg!}e/g!}eCg!}eFg!}e:g!}e@g!}elg!}eig!}eUg!}etg!}ehg!}er!wr$S3h!}<-g!}e:h!}e3!z[$!}X@!t+&i!}X?i!}X$h!}X5i!}X,pO5Q!}S&p!}S~!}S&6hS3j!}S3j!}S5j!}S0j!}SAj!}S/j!}SCj!}SFj!}S:j!}S@j!}Slj!}Sij!}SUj!}Stj!}Shj!}Sr!wr$S3k!}&-j!}S:k!}S3j!}SD!t+&l!}S?l!}S$k!}S5l!}S,q!}S,q!}S~E!#I5%103010101p,3RFCp,3L!s+$Hmcp,3PQHp+01Op+01RftfpflfWfSf6f2f1O>i2F2t0!sv$F!|\'`Q3ap,1tO2S3mQ3KO3g018HS3n!sE$K!uP$!ut']!#Y%$f0O5i2G1z!to$Gf1Q3mf0O6!sO,\!#YR&mO5g018fQ3a!sj'g01:7S3op!#fd$1tO6Q1H!t30mQ1bg01;N!tk-!$>Y-!sM%1cQ3m!$HE%q!sX%<W!sX-r!sX:!#`'$sQ1^g01=`S3t!$8u$!sU:1GQ2\O1S3uO2S3vQ1^Q3[!sX,!sU61lO1S3wO2S3x!t4%?DS3!$:'%!#xW9^!ul%Q!u^4^Q!uS$Q!uE4^Q!u:$Q!u5:^Q!tz=^Q!tg$Q!tb3!#b$Ic!#b$%a!#b$Tb!#b$9`!#b$+_!#b$/!#6W'!#b$:!#6b5!#b$Ee!#b$X`!wl;a!wl;a!wlAa!wl>a!wl<!sg-b!tG;b!tGAb!tG>b!tG8!y3Jg!y3&e!y3Uf!y3:d!y3,c!y30c!y3C!#9e5!y3Fi!y3Yd!wQ;e!wQAe!wQ>e!wQ:!se-f!t+Af!t+>f!t+6!xUJk!xU&i!xUUj!xU:h!xU,g!xU0g!xUCfp!#b''!xUNm!xUYh!w6Ai!w6>i!w68!sc-j!sc>j!sc4!wqJo!wq&m!wqUn!wq:l!wq,k!wq0k!wqCj!u~$!vf$!wqM21!wqYl!vm>m!vm4p,3Hsp!v9$IQ1X!u{$O2S3zQ1I!#H}$2SO2S3{O2S3|p,3Htt!sT&3OQ!$i=,3}!sk'c!s=+!#MB'!sL'!#MC:!sF'!#MD$!sc&!#o'$~O2S40O2S41O2g01@h!sE'!sj+zO1S42!ug,2S43!to$!s7&!sK$NO1S44O2S45!sn$BD!sC'PQ1D!tD-c!u+$Q!su-!xM+2O3g01C`!tP03RQ!$dB,46!s:$B!tH-!#s5&!$f#+S47O2S48!tW$E<!uG1nQ3mO2S49!so$mQ1qO2S4:!sR$FV!sR1JQ3pO2S4;Q1MQ3pQ2!u0$2?O2S4<O2S4=!s]$H0S4>!#Ed'25!#Lx$!%Ti3!$jE-O1S4?Q!#F/$dfyg01IFS4@!t,$RO2S4AQ1MQ1J!$nC$4B!t]&2!xL$!s?%S!#Q&,000S4C!sK'!sY$Dg01InS4Eg01JJS4F!t&%f1O3pB0000i2H2Ha!{I$HS4GQ4DQ4E!si'!t'/!sF$HQ1~i2I6__sat1pB212Ii2J!s6%2!s6$JS4IQ4Ep-0!#mV$JnS4Jg01KNS4KO1g01L:S4LQ!s3'ZS4MQ1Df!xF$Ng01M8S4OQ1D!sE$MVS4Pg01N:S4Q!s;'NeS4Rg01ODS4SQ4Sg01OdS4Tg01PDS4UQ!sQ&Q4RQ!sG$Q!sB%hS4V!sB:QLS4W!u#%R7S4XQ1DQ1JO2S4Yg01RZS4Zg01SAS4[!sA$3O2S4\O4g01SdS4]O7S4^g01TDS4_!t27f3O6S4`O7S4aQ2nQ4SO1Q4^O8g01Th!sX,TO2S4bg01UJf0f2Q3fQ2Gg01V<S4cO2S4dQ1P!s9&\f0f2O2Q4cO3dg01WH!u,%f1O3O4S4ei2K4__ff!w_$Ki2L8__varmap!s8$Li2M5__wi!#o[$Mi2N4__x1!x|$Ni2O4__p!s4%OS4f!xA%Q1HQ3S!wu%g!y?%!s3%h!yA-N!s+$OS4if0!#4]$!{t$4!|B$j!#5D$4kp,!#6/$]O3i2P7__arith!tZ$Pi2Q;liafast_de!t~%QQ!yq-Q4J!yZ$Q!yb&Q4NQ!yN&Q4P!wI7Q!y09Q4`Q!y-9Q!y%'WgS4l!tB$\Q!y2%!u@%mO3S4nQ!y2$XJS4o!sA$!sG$!}5%pQ10Q1fO1O3S4qO4Q!y@%rO7S4s!xu,!tL>Q!t-$Q!t%&pQ1<O3S4t!sq&O8Q4bQ4e!xO%!xC%!x:%!x2%!x&%!x#+f1!wS%f0!u7&u!wQ&vO2S4w!sC&1!sC&x!#5@%1G!$&c$2S4y!~o0!xT&f0Q2M!x:-!x/%!wx%O:Q1HQ!%dj$4jg01XmS4zQ3aO1O2!s>%g01Z8S4{!s;$p,1S!#:@$4?!}7&|O2!sQ'!si%[CS4}!si0Q1cQ!s9&!#6p%!%wo$S4~O2S50!s|&!sq%O2Q!#7N-6!%hr$!#7+%ep+01`!y~z!xU@!#3y$XO2S51!x`$\!xR&Q4`O7!yBJY!zJ%\QS52!zn&51O3S53!yGY!vz$Xf0O2f!#>w%1JQ1Tf1!tx&4!x~:3{!#Co$,3Hsp!y$1S55!}}~!}}=!}r$ZQ!}<+O7S56!vuJ!~Z$53!vj&7!sn$!}9_f0!%mw&58!z}&54!vq&9Q!|t<3z!vt0S5:!|y;1c!%q0%2S5;Q!}#2Q!|z&Q1Y!xB&X!|y%5<!|y-5;Q!|t350!sY%!sN%!#E8%!#Gu$9p+029!%}v,UO1S5=!%}y$5!%~Y$!}<$!&#21!s]3VO1S5?!s]&@!%~X$2xO1S5A!s_=3u!sW&B!sW%3<O1S5C!sW=2^!sW&D!sW&9O1S5E!ti@3QO1S5F!s_&G!ti&~O1S5H!s_72<!t&&CO1S5I!t&=42!sz&J!vD&2MC!vE%!u07Q!sS&K!t+%1YO1S5!%qA'O!#_SM2<!#N|$2:!#N|S2;!#N|829!#N|'28!#N|-28!#N|A27p+026p!#G_$!#N|K>!#N|L!#NX$!vr/;Q!zWB<Q!zA$!z97<Q!z'$!y{7<Q!ym$!ye7<Q!yO$!yG7<!yG%!y?7<Q!y1@<Q!x{$!xs5!sl1=!uC==!uC==!uC==!uC==!uC==!uCA=!uC7!{6J@!{6&>!{6U?!{6:=!{6,<!{60<!{6C;p+02:p+029!{6NB!#W4P!vW-?!xM=@!xM=@!xM=@!xM=@!xM=@!xMA@!xM9!sj1A!t~=A!t~=A!t~=A!t~=A!t~AA!t~5!zKJD!zK&B!zKUC!zK:A!zK,@!zK0@!zKC?p+02>p+0!u^'!zKHF!zK\C!x0=D!x0=D!x0=D!x0=D!x0AD!x07!sh1E!ta=E!ta=E!ta=E!taAE!ta3!yiJH!yi&F!yiUG!yi:E!yi,D!yi0D!yiC!se$Bp+02A!yiNJ!yi\G!wk=H!wk=H!wk=H!wkAH!wk5!sf1I!tD=I!tD=I!tDAI!tD1!y/JL!y/&J!y/UK!y/:I!y/,H!y/0H!y/CGp+02Fp+02E!y/NN!y/\K!wN=L!wN=L!wNAL!wN3!sd1M!t#=M!t#AM!t#/!xMJP!xM&N!xMUO!xM:M!xM,L!xM0L!xMCKp+02Jp+02I!xMNR!xM\O!w1=P!w1AP!w11!sb1Q!sbAQ!sb,!wkJT!wk&R!wkUS!wk:Q!wk,P!wk0P!wkCOp+02Np+02M!wkNV!wk\S!vlAT!vl,f=!s@0U!#T?-g01]4S5M!s7%O2d!x#$5E!&Iu$cfg01]W!vm%3memp,1!&8q2!#vJ$1X!%0#$3|!ud$!&F,%!&Jg$S5N!w]$u!sj%!s=,OQ!#Y3'2O!#Xh&!#Ye%!&Hn%5P!sG'V!sG0!tS+!sL%QO2S5RO2S5SO2S5T!yWJZ!yW&X!yWUY!yW:W!yW,V!yW0V!yWCU!w}$!xI$!yWN\!yWP3|Q5TQ1HQ5NQ5S!vDJ^!vD&\!vDU]!vD:[!vD,Z!vD0Z!vDCY!wv$!w0$!vDN`!vDP!v;&HQ5OQ5R!vDJb!vD&`!vDUa!vD:_!vD,^!vD0^!vDC]!wv$!w0$!vDNd!vDQ!v;%HQ5PQ5Q!vDJf!vD&d!vDUe!vD:c!vD,b!vD0b!vDCa!wv$!w0$!vDNh!vDQPQ5Qg01^o!u^$!$'^$dO1S5U!$-'+2S5VQ1I!s7+!sK$eO1S5WO2S5XO2g01`Q!sh$!$%V't!sc,YQ1M!s7+!sc$!$y<-V!$%/'5ZO1S5[O2S5\O2S5]!s^0!$,=,5^!tA$b5!u'-!${8'2!t,1!s8/zO1!s$;S5_Q3rO2S5`!#jL%3r!$/m%1T!$-P+!uM,O2O2!uB1!%pI612Q!&n:-!tB3aO2S5b!uC$cW!z?%!xw'4IQ4E!#otp^!#otBg01dbS5c!#t%&OO2S5d!#p+,e!#p+'5e!#oLBS5!$Px$HQ3SQ3\!#BO$4hQ1Mf!$YI&!#o9-S5gf0!|+,h!|+,!|T$O2!#o?/!#?4$Dg01eIS5h!vY0O2!sm,!s;,3O3g01fPS5ig01g1S5jg01h?S5k!#xE%ig01iKS5lp+02kg01jU!t1%k2S5mQ1Dp,1SQ!s0$Q2x!s/&1Y!s/&!y9+!s>&J!s/%!}p$!s1'1K!sS'y!sS0!{J+!sb1!s/63r!s/'p!s/'B!sq1m!sb=9!s8,4J!xt$O3!s$IS5ng01kRS5oO3S5pg01l_S5q!#5@/!wL$g!#4m'fO6g01n3S5rO4S5sO3S5tg01o=S5ug020KS5vQ!&~t9!s%UbO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@Q3=Q1^Q!uG8!sI%AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO4S6HQ5mQ5jQ5uQ!v8J!sc%IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6!&Q'$WO1S6VQ1^g021YQ1\g022gS6W!|M+1O2S6XO4S6!{W$5jg0245S6Zg025CS6[g026OS6\Q6@Q5vQ6P!sY%]Q1JQ3wO3S6^Q6[Q!vI%33O3S6_O2S6`!uk,6]Q3:Q1b!sf$!t{$aO4S6b!sH&6ZQ!sj&\g027]Q6G!$_1$6@O2S6c!#9P31Q36O!xT$d!#6q'6eQ2}O3S6fO2S6g!tK01J!tK'!ws$hO4S6i!sH02^!xT&!x%%jO4S6k!tm-[Q6a!sm$!tX+!tH&S6lO3S6mQ!tF%n!sZ-mQ!v#%o!t8-a!tZ-!x-$pO4S6q!sH02^!sH'!xU$rO4S6s!sH03:!t|'!y3$tO4S6u!sH1w!sH'!yZ$vO4S6wQ4JQ5jO1O3S6xO3S6yO3S6zO3S6{O3S6|O3S6!vb$~O3S70O3S71O3S72O3S73O3S74g028kS75!#6Y&!%Jl+!s&$!%J2$n!#5k&1D!#7u$p!%4{$3pB012G!#;IH!#:pB2:;S76!$/b-!#:S?77!t\+f0!tZ%1!s>$8f0p,1KO1!#9~-g02:bS79!u<$!$51$3PQ2^g02;BS7:Q1^O1S7;O2O2S7<O2g02;bS7=!sW$7<!#=|v!$2qE!#;n&S7>!$2v/S7?!$/WF!#>Q'S7@O7S7A!$/Z+!#?`ZQ5c!$:/,0Q1:!#G>%!t5%BO7S7C!#?XBQ!$3g+!uX%f0O2S7D!$0,$1OO2S7EO2S7F!#?q-4<!wd%G!#?t-!x[%p,2HKO2S7H!#?c0O6O8Q1vQ4L!&h&$7IQ7I!tI$PQ1?Q7IO1S7Jg02<ES7K!{j&jQ2=Q1cg02=KS7LQ!#?N$lQ5pQ!#<71i!#<<$!#<7&gO6Q5rO4S7MQ6@O2Q3=O2O1Q1^O4g02>US7NQ7I!uc%O!#AQ+2?7S7Pf0O1Q7LQ7MQ6GO2O3O2i2R2bs!vR$RO2eQ!#A8+Q5sQ6HO4eQ5iQ5jQ5tQ6YQ73g02@4!sK+2~Q1O!th$!#F+'1cQ39Q6VO2S7Qp!$h0$~Q4E!{>3g02A@S7R!xx&!{H'!{1WYQ4ZQ7>!~5+!sS?7>Q5c!zv,!~d=!#L/+!#D{,M!u],OO2O2f!$nU$Pi2S7!$E#%!s7$S!~,&5fQ!#FK0i!#FK0d!#FK0!#5>el!s+-!$D~&38O2O3S7S!s6&6V!s6%TQ76!sX92}O2S7UO3g02A^S7VQ!#39'2dO2S7WQ7>O3!}N+!}DF!%Fn$c!$DO$38O2!tU$!s8+2}O2!#M|&!w6'!#Qt%!};'S!#6p0O;Q1vQ!}#/7JQ!|r17Q!|'&Q!{t,Q!{o&!|xBQ1!&[p'O8O3!#S1%!|3$!tDC1c!|t'U!u\&!tT=!sO&X!}E%!}?<Y!}?1`Q72!#;{$Q3C!w[$!$=/&3CQ3wO2S7XQ3>O2Q1IQ34!~n%Y!t-&G!$AX'!$>v&D!}R6BAS7Z!sA$MQ1Df2O2S7[f1Q!}g&O4S7\!#:6Z!$Qz84O6S7]!{EB!$S#$2!#:T'^Q4Z!$ML&7O2S7_!#8x'!$FW,g02B_S7a!#3bU!|+17^O3S7b!|f'w!|V%c!tS$!}&2=O2S7dO3S7e!|3+!uo95O6S7f!$CsDi2T4__x!x4%T!s+$Oi2U4__p!s:%U!xB01Hf2Q1If1!v8$O!$L<,1cf1f2O2!u7$!$NS$!t}%gO2f!$HD6T!s+$O!s+$Uf0!yl%Q3CO2Q46!#Q-'p,1SfhO5!#5$/!zR%1JO2S7hg02CCS7i!$@F$7jO6!tc,7L!{P$]O2S7k!{'&l!s?-@O2S7m!tw&nO!'5v&7mQ33O2S7o!s4$k!t9&pO2!|U6`!|U1bQ71Q!#Ep-!$~;%Q3mf|!|n'!#S-$!%#\$m!#Ei377Q78f0Q3m!#4K0Q79Q3m!#D7-Q7:!#QQ$7q!#?L$rO2Q7=Q3mQ7r!#D+~!#D+=nO2S7s!#D#1t!$LXG!sg%qO2!s^+uO7S7v!#D/i!$Lo'7S7w!#CtMn!#5B$x!#Co%qO2S7y!#\_04y!wF%z!#Cl0Q3mfg!#\J2!#Ce&!#8>I!z{${Q3:!#8A$b!#8A>aO2S7|!#8D?b!zm1gQ70!#8D57X!~2%Q3P!#KC,2QO2S7}O2!#tP$S7~Q6eO2S80!|I,~!#=~$8!#GD$82!#8o6!#3V,!s%$5mQ4Kg02CdS83g02DPS84!#E;$E9S85!sM$\O2S86Q!s?+bS87!s1%FKS88Q!#?,&89Q!sX&!&/{$O2S8:O3!s;'[O2S8;O3S8<O3g02G4S8=O2S8>!tU%Q!s/~!s/[!}v&O3S8?!#^p%8@!#_7>!~H+!#<]$!#<c-4O2S8Af2!#<c+f1!sA&3O2S8BO4S8C!~~C!#;=WnQ4ZQ!$[,%!#<b$7O2S8D!$WL$8E!#H:G8D!#3a/!$\W-!#4yO!#=O\8E!u#&F!#4c+5_O2S8G!u8'!t'X!so%aO2S8HQ4ZQ!v/J!$_c%Y!#62&8I!v4$!tQW!uH%7s!u=`!vB$7s!#Aw&~O2O3S8J!uH1!ts%S8K!x-~!x-6!z@$!wma!wb%!#[6,!t?@m!wb2L!um%M!u5^!wea!wO%!u5,!t`'NO7S8O!wRZ!#EZ96O6S8PQ!#G[-!#?Vn!#\L%!#3P$!'iZ%2S8Q!#G@A7O6S8R!ta-!veW!#Hm/!{X%V!v}$Q!#\V0!'T]&O3S8SO3Q4\O3!#S7&eO2S8T!#RM,!t~98O6S8UO7O8!s$'!$f=ETi2V4__x!#E/$Vi2W4__x4!s4$W!#I\$!#IT$i2X4__p!sN%X!#=58!$eZ%uQ1Tf3!$ez$8VO2Q1If3f0!#zH$!$fF-Tf!$gA%8W!s-&XQ5_!#JK'5aQ8WO!$ek&!s;&8XQ1n!#Jn/nQ4~O2S8Y!sT/S8ZO2S8[!t?/f2!$r]$8\!t41!$y`$!$qC-8\!t3/8Y!sH-S8]O2S8^Q1Hf7Q1If4!#LP&!#a%06O2S8_f9!#Li15!s?%`!#K&$8a!#At'f7Q7}O2f5O2!x`$O2f;O!%%7/!s+8!#M;0V!s+$W!#MG-!s+$X!#MM$81!#MM$!%wU$!#bh$8bQ46!$8\&K!#Me07fdfefh!#b]$<!#K$0hQ!#MX,!#MB/cO2S8c!zu&d!#Cw'8c!#Cw%eQ!#M79g!#EH0iQ6~!#EH/!#G1=kQ2=!'l@$!#Fu&S8f!#Fx02x!#Fm-!#EB%!#N>-!&$=%Q2xp!&MM$!tI$2xQ!#NA'2x!#m+6!#MN5!#WD-!~|@bQ76Q7b!~8+!}fE!||'!#]h%f0f1O2S8gQ8g!#]F&!y#%f0!%5^'!#HT$!#P022xQ!#Om&!s1$!#Z851!#HD+Q83!#Gy$!#GF&_O2S8h!s:'7!s+$!#Gx'^O2S8iO!sY+:Q!#Gq$jO3O3Q!#Gn$k!t#95yO2!s71!|8$l!tL1`O2S8m!s|&n!s|-o!s|'!s/+k!s8=!tQ:1bO2S8pQ8n!s}+q!sY=m!s/'6!t]&r!s\+s!sS'q!tI=!sA5!s\Ps!swF!s\k!tp@!#KB'!s$i!|Z+!#K&~!#K&$8Q!#Hv%t!#JwHQ!#Jw1S8u!#Jz~!#Jz8t!u&&v!#F$j!ut,!#HB&w!stYv!#ESj!t`5xO7S8y!w3C!#Eu\!w>@!#e0$OO2S8z!uY$^!#H|'{!sxY!#D>$^!#DA%7WQ8DO3S8|O3Q!#P?'3RO2S8}!t9+~!#G%]8D!sm'90Q8PO7!#Ru]8R!|4H!%8$'91O7S92!w`[^Q4rO7S93!#`qC!w8@!#wS$!#<^&S94!#=6C!#aF0!#H&+!#H+H!#G|$!#Gt4!#GcA2!#G5$95!#Gc$2!#Gc$S96!#Gf/8V!sM&7!#G\2V!#G-+98!s>&97!#FR0!sL19O2S9:Q8^!#FE%3Of4!#FR+cf4!#uu$f6O2!%M[,8_f7O!$Dq%Hf9Q1If6!%1v%!#z`'!+<^$!sk$5!#HN$9;!%2B&9<!#{/,cf6f7O2S9=O2Q1MQ9=!#d\%!#G'C!#G1If0Q3zQ3~!%N''!$X2%w!#Fq3kflp+02Q!#Fs0!#eh%!#Fy&!#epF{Q1J!#eeEh!#w$Ai!#G@0kQ6}!#F9/!&Mz'!s'%!&e1$n!$C='!#D^&!s4$!#m\:!$]w%!#DT1!sg%7<O2Q7=!s3'!%:D/!#DU9g02G`S9>!s1%HI!s-&jS9?Q17O1O2S9@Q8h!#DR+i!#Bb0]O2S9A!#E60!#f;$^O2S9BQ!#f'$!s?$9BQ8;O3O3S9C!#>}%8=O2!#?z+!#cn78Bf4Q8AO4f1Q7[O4!#oRC!#5F?D!$$^+!$$@%p!#Vr&jO2S9DO3!$$E$!#4&&E!#:Dv!#:9$!#X&'S9F!#:9]8QQ!#:'&!#9x+9G!#91%!#7q]!tI@\Q5cQ9!#:I+H!#Yy-C!#6z_!zp2!$;e$2Q!%Yj&f3O!%Yc/!#5b+!#5#,cf!$+Y%f3!#5b'f5!#5I02O2S9IQ1Mf!sA43O2S9JQ1Mf3!$7Y%!#4{Rf0Q40!$Nf+!'9a+!#4v'2MCfifk!%zA$O8!#4r5!#4jH2^!$+lEj!#4jAk!#4j0nQ6!#z|0!#:m'3mQ6lO2S9KQ80O2Q!#rq8Q!#3y<Q8p!#3I0aO2S9L!#3f3!#Qb&9AO3S9MQ8:O3S9NO3S9O!#3B'S9P!t,&!s/+!#OY5!#R^46O3!#Om$9QO3S9R!su+S!sl69O!sE+T!t<'!s/+S!s/4T!#M{:!#MC~!~l/4mO3S9UQ!#n3L!#q<$!#4>'!#EE\PQ!#lr]8R!unX!u`%!#L9g!#h;'!#jf%9V!uCE!$$^-!#j+r!#L'+9W!sVB^Q!$GR-O7S9X!#j1_!$3r16lO2O3S9YQ!#jG77^Q8SO3S9!vc$3S9[Q8TO3S9!#pgI!sq$9[Q7U!#Ml%\!#IC5!#IAw8\Q!#it+!#GK'5Q8Z!s0%7!#hg+4!#G?%]!#hE14!#hE+9^!#9<+n!#:G$If3!$/'$2S9_!#hM15O2S9`Q1If5!$Ct%S9a!t?,5!w=$!#hK+6!#hK$7O2S9b!#f9$9c!#I-&Q9b!#f9$9d!#:l$!#HYg!#L^%j!#L&0p!%\~-S9e!s?';!#LQ1!%St,S9f!$zl'!#i:$m!#I=%g!#i0$;!#FR/!&2P%JO2S9gQ7iQ3mO1S9h!$7u5aO2S9i!#:4%jQ!#iC&8e!v3$i!sk&kO!#iC6n!#;=0oQ6{!#;=59K!$@x$!$@n?!#;/5!#9w46!#:e%l!#:`,m!#9/&m!sg4!#;S&9A!#G`%!sY&n!sP69l!sE+!#dq&!s/,n!s/4o!#:DC!#HS%[f1Q8BO4S9p!#:T|7^!#:T%q!#\A0!#WcE!#5z'O7S9r!#`qZfQ8xO7S9s!#;@\!#:ZWq!#:Zj!u}+!#:Z'tO7S9u!#:]M!u7X!#8_,7^Q7dO3S9v!#8CM7^!#_%&3O2S9w!#8N;!#8LQ!#8F9!#4~%xQ!#ZT+!%/]$9xQ1Hf4Q99!#8F$!#3n+f3!#8F%y!#8F13!#5Y,zO2Q9_!#8z-!#7a%f5!$Y8$!#YT+33!$G%$!#7H?!#7B6!#7<+9eQ!#6M,!#6I,O9!#6D/9gQ!#61,9jQ!$FT&7oQ!#5h9o!#5h0qQ6z!$E}0!#KZ,!#wc23p!#wcA!&=x%Q3pfx!s|'pQ!#OJ&Q3p!$F{<p!$F{5p!#uq'!s1$!$F`^7C!{m,!$D;J!&S_&4<O2S9{O2Q!$Cw4pffO!$Cw6!w`'!#OIF|!#]5Hp!#OIAq!xH1sQ6y!wc0!&<P%Q3rft!wc'r!wc-r!wc=r!wc6r!wc,r!#zV-!}B,8?!#[77!$?p%f3!#[M23!$@3,!s2-!#[`$!sa3[O4O4S9|!$LIv8G!#4R/S9}!#GrI!#mY'!$A,/dO2S9~!s4'VO2S:0!#<z&ZQ8H!t5':1!$;e\f!tpA:0Q5cQ9~!t9+2!#Zm-w!#6~W!#H=/HQ1IQ5_f0O2S:3!#5b%0!%-r'!$V'$O2O2!$A%$:!#iM$f4Q1M!#Hf$S:!&=h%!#ZP%!#hD8!#657f0Q5]!%1Q4Q3rf3f4O6!}U6!}MI!#Yp&!}M@r!}MBs!}M1uQ6x!}M0!&AH/!s/+fp!}Y'!%4X'!}_+!sI'!}e<!%2u&!}k5!ss'!#gq%!s7/!}w0!$VAl!#b]^!$GJ%[!$Ux+:6O!&#V1!$r#D!zm1H!#8$-5[O2S:7!%~|%!$qk0!yr,!we,f4O3!yd\!$U%&!#`V?t!ydBu!yd1!$|M'!yi0!&B|/!s/+fk!yi'y!yi4y!yiCy!yi<y!yi3y!yi2!yfq!yL@!yF%UO2!#7f0:8!z+D!$OA+W!z+-9!z#PQ!#5_+U!#5_$:!$\2$5WO2S:;!yy4!vw-f5O2!yp]w!ypFv!ypBwO4eg02IH!yr%O2O6!s$;g02IiS:<!sf/!%,Y%HQ74O3O4S:=eQ:=g02K6!sw$!t;'jQ7MO3!sU'w!s/'!%+x&!%,K'!%,v'!%-I'!%-f+k!s/'!%/v&!%0I'!%1U+!%2$&!%3$&Q6H!|:'!#Rp2!s$,S:>f0O4Q!uQ+jQ7MQ:>O4S:?eQ:?g02LJS:@!w$$!%U{&mQ5>O2S:A!%}A=mQ5@O2S:BQ5AO3S:C!sG6BO2S:DQ5CO3S:E!sG6DO2S:FQ5EO3S:G!sG6GO2S:HQ5HO3S:I!sG52<O2S:JQ5IO3S:K!sh6JO2S:L!%Xx-S:M!sN6KO2S:NQ5LO3S:OQ4EO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2faQ:@Q:CQ:Uf]!s1$EQ:TfY!s1$GQ:SfG!s1$IQ:RfQ!s1$KQ:QfM!s1$MQ:PfI!s1$OQ4EfHQ1~O4!s$1!tt,!wP$Q!%%L'm!%%L5j!zw$!$wR'h!%%L&:VQ6@O2!x11:B!sv&:V!#~d$!sD1D!sD-\Q6@Q6WQ3!&?7$:W!sT4F!sT-U!sD4H!sr62}!sr%X!sT4J!sT-]!sD4L!sD-j!sD4N!sD,5vQ6BO1S:Y!sL&4E!#C3$!s$,S:ZeQ:Zeg02LeQ:V!vv&mg02N3S:[!$#?$NSS:\O2S:]g02OaS:^Q1DQ:\Q5=Q6@O4Q5mQ:]Q!s=,?Q6h!s=53uQ:W!s=52^Q6U!sk6FQ:X!sT6;Q6]!s=542Q6j!sT6QQ:YO4Q4JQ:]!#3%4S:_O3S:`eQ:`Q:@Q1HQ2MQ1Mp!&Rb6!s%~!s%H3VO1!s$~1S:aO1S:bO2S:c!#j-%!$2^&2xO2S:dQ1MQ2xQ!sJ%eO2S:f!sM01YO2S:gQ1MQ1Y!sM&hO2S:i!sM0!%Sl,:jQ1M!%LF,[O2S:kO2S:l!t$1JO2S:m!&V=%!wa%5Z!u,%nO2S:oO2S:!&]B$!'%9/!sD%qO2S:r!sx/p,1KO2S:s!x]%K!sO&tO2S:u!t|1!%WI+:v!t|$!#Ba':O2S:wO2S:xQ1HQ5]Q1HQ!tT+!t}2:!+B1$:yO2S:zO2S:{!sL${!t<1rO2S:|!t6$r!va&}O2S:~!sM&!&Zn'!sB$;0O2S;1!si1!&\`+;!'P~$!&\`6!%F-,;3O2S;4O2S;5!sp1mO2S;6!sj$m!t?&7O2S;8!u_9!v/$;9O2S;:!so1!s:$!u0%9!so&<O2S;=!si4WO2S;>O2S;?!#9v$;@O2S;AO2S;BO2S;CO2S;DO2S;!sD$FO2S;GO2S;HO2S;IO2S;JO2S;KO2S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2Q:@Q2MQ:c!#FO%4fQ4if0Q!&U8'2TO3S;R!#GB/!#Mea!&SDJ!#M?,!vL%S!#F<&;T!#M0O4w!$zz$!sl%U!#Ly7!&Re'!ug%V!#F0/4Q:@Q:fQ;!#=T$dQ:e!#pU-!#p[A9AQ!$Sy+;W!sE386Q8j!sE+X!sE&!s/,W!#oU2S;Y!w5+!#o@D!#ld:wQ7fO7S;Z!#mMZMQ8PO7S;[!sg[{Q!$i4/!#MDQ^Q8U!sd-94O8S;\!#k7_B012Xi2Y4__p!$h0$Y!xO9!$Fc-95!$Fc$;]!#y8195!#y8+;^f3O2S;_!sa,4x!$fc11!#kZ'f5O2S;`!#3A%3Of3!#|%$Q1HQ9Jf9!#kX%JQ1cf4!#{x-S;a!#kYR!s+$X!s+$Y!~V$Q41!#|%+!#mL/!#|%0;b!#|%+!$I-0!#|%-;c!$FB5gfhfn!|y%;!#3_7!s%2!w?-!#zH4!#y_'MQ!$`L-;d!|N'!s/7!|`2!$4MM!$2]=x!$2]^8N!sd]U!s@<!$T;;90!$q\:9O6S;e!$T%_!t$::O6Q91!s|s;O6Q4r!s|/!$33?bQ5cQ!#9@'!$0piB0!|R$012Yi2Z4__p5!s4$Zi2[4__p6!s4$[!{@B1Hf4!|T&;!$0w1!#3S0f!#x604x!#x+1!#3P+S;g!sR%8!#?n&cf3!$DL%!$C~$!$S0&9`f9O!$2c';!$1O$2SO2S;h!s:%=Q1IQ9]!s;&iO2Q1MQ8`Q:bO!$rek!#46$!s+$Z!s+$[f0Q2M!$Ru%3}!#y5$!$R~>gfhfnfo!#3d$?!#=\5iQ;P!s/$gQ:hQ!&cXc!&bgJ53!z72!#@NM58Q1MQ54!w11!#@L'Q!&b'1!u^%lQ;O!s/$jQ:k!#ixy!#c8D42!#c81!&j11^!#iYSIQ42!&iL'!&th6f0Q45!#Me'fm!#iN0!v$z`!#e]L44!#e]'!v$-:6!v$R!&h\&!su$2!#F_$5[O2S;j!v293!v2<!yH&pQ;N!s/$mQ:og02PA!t8$Ig02Po!s1+QdO3Q1JO4S;kQ3fg02RIg02RoO2S;lO4S;m!sk$rQ;MQ:@Q3ZQ:q!#J|1!'Sb+!#Nd&!$[c%3Hmc!wv:!#6+3!#H97>!s+$@Q!$x&,!$ZB+6Q!$Yt/S;!$8a&!s/~!s/[!$t\M!$\&8Af2!%@}/6O2f5!$#a18BO4!$:x|!#~T$2!zR$o!$;'$;pQ!$u+'7^!$s$$;q!$62G!$I]$;o!|I5!}aQ!uF];q!u#&rQ!$u%i!uq,!%@:]!t]%!$<7f!t]3!w&~!w&5!y1%!vth!y:'!$>N%!t]^!vth!t]2!vtE!$eP[!$d{<9GQ8U!x@^;eQ!$cn/!#ZXLn!#yk+;sO!$tM]i2\4__x!#H$$\i2]4__x!#H$$]!#;b%B!$RN9!s%%!$>I%;Q54O!%`J$!$d&+;^Q!#G}%!$@W+7!$A3$;t!#TW17!%<<2;t!#HO17!'-0-1PQ1Df6!$fC+7O!$fC96O!$SH'cf6!#Hu%7!#Hu'f:!#Hm&<Q1Mf5!#I#$Q1Mf6!w,$!#HSC!#HYB\!s+$]!#>q$!s+$Uf0Q3ZQ40!$BK$!$fQ>sp!$fV$:fgfhflfn!#=d%>!#?P5uQ;L!s/$sQ:t!#Bpx7?!#E@b7D!#E9>8b!%zW+!#E7~!#E7+7@!uE-;s!#D]T7E!#DV&!yD0!uL/1!$Z?'!#m2%;u!u]:!x8&xQ;K!s/$vQ:w!uqy:8!x8c::!x8?5X!$-%+8!x:~!x:/!$0M/!#6JK3:!#JX+!xlT:;!xl'3:!xl:5V!v$<!x]%5]Q;J!s/$YQ5\!#Hi2!v?maQ7]!x`W!#8N2HQ4g!%LI$!xi6!#57'5^Q5\!$:g+7O4!xr8!u\t!y4=6O7!ux1!#P+K!ux5!xk%7O2!v#$!#P'6!v#0Y!v#<!#P4+IQ!#OJ%{Q;H!#P@&zQ;kQ!#Og$v!sC'GQ!s2&~Q;F!s/$|Q:}!|dy9}!#3,c3!#3,?bQ3rf6!#QTF!$OD,!$ND[7fQ!$Lc]8PQ!$L6/;T!$\6l1Hf3Q!$Kl&5Q!$Kc$Mf2!#a?6!#?R6!z--]Q5`!$Kd86f7O7!z<5;1Q;EQ:@Q4;Q;0!#VT14=Q3pfi!#<}~!#<}-B!v~2!#77R9{O2Q!#z+94;!uA6!uy&5Q;D!s/$2Q;4!#`g~!#`g98}!#`_r3R!#`_C8!$'G'fk!#`_~!#`_P!&/6'!#=dV;3!#=d]!#a1$7!#a1+;3!#=k9!&+q,!vY3!yg&8Q;C!s/$6Q;7!#H\yt!y=YS;w!y@,7x!y9<S;xf0Q4:Q3mfj!~_~!~_0uO7S;y!~b`7yO2S;z!~e<9!uG6!#<v+B!#<v%;:Q;A!#<v%;9!#<v&!s@$=Q;@!s/$;Q;!$Wnca!{KJ!%KK$!#oQW!'b6&Q!&5N$8O2S;{!#o[7!$3Z~!$3Z;7S!#q|\4wQ1MQ;{!#q|:!$3:6;?Q4E!xH'>!xH+!$IX4!s$;Q!$98,g02SUS;|!$Ir%n!$Ir5k!$Iw$!$Ir&i!$Ir&;}Q6?O2S;~!#xE$;~!u<$O!$@p0;|Q;}Q6AO2S<!+cq$Q<0!sO>BO2S<!&I0%<1!sO>CO2S<!#5A$Q<2!$^5$!sO8DO2S<3!sO&3!#\k$!sO8EO2S<4!sO&4!sO>FO2S<!#@q$Q<5!sO>IO2S<6!sO&6!#Nj$!sO8JO2S<7!sO&7!uC>KO2S<8!sO&8!tI>LO2S<9!sO&9Q:y!sO;MO2S<:!sO&:!sO>NO2S<!#P?$Q<;!w`>OO2S<<!sO&<!sO>PO2S<!%RW%<=!#;C$!sO8QO2S<>!sO&>!sx>RO2S<?!sO&?!v=>SO2S<@!sO&@!w`>TO2S<A!sO&A!tI=1ZQ6TO1S<!{#$C!sW&CQ!+mg$!$P15!s$;S<DeQ<Deg02T_Q;}Q5mQ:[g02UnS<EQ1!{5$FQ:^Q!s4$Q6?Q:bO4S<GQ5mQ!s@0A!s@&H!s@4B!s@&I!s@4CQ5[O4S<J!s@4DQ:nO4S<K!s@4E!s@&L!s@4F!s@&M!s@4IQ3:O4S<N!s@4J!tP&O!s@4K!st&P!s@4LQ:yO4S<Q!s@4M!s@&R!s@4N!uz&S!s@4O!s@&T!s@4PQ;3O4S<U!s@4Q!sZ&V!s@4R!u+&W!s@4S!uz&X!s@4T!st&Y!s@3<BQ3WO4S<ZQ4JQ<FO1S<[!#x]D!s$%S<\O2S<]eQ<]Q:@Q!#H;'1J!#8C2mp+02l!#8C'kQ1[f0O8S<^!{@&^!{@&S<_pB!,t~$H!swQ!&?#$!s|%`!s|&`!s|+a!s|%S<b!t#T\!sz%c!sz&c!%>J&<d!sz'e!szT]!sz%f!sz&fQ1GQ3UO1S<g!t&%h!t&'i!t&T^!t&%j!t&&j!uz+k!sz'l!szT_!sz%m!sz&!+Jj$O2!sw'n!swT`!sw%o!sw&o!ts+p!sz'q!$Pe$<rO2S<sO2S<tO2S<uO2S<vO2!$^1$VMS<w!t5$f0O2Q<_epB0123Q:@Q<bQ<v!{K$w!tR$!sH%a!sH/eQ<u!so%Wk!tq$!sJ%d!sJ/iQ<t!sJ%Y8!u8$!sJ%h!sJ/lQ<s!t8,k!sH%k!sH/nQ<r!sl%ZV!v5<f0O6!sZ-q!$qu%<wg02\A!#Mw%!t&$p!t&'!#C,2!wO2g02]ZS<x!#Bn$30!#Bn5!tS3!#Bn&<y!}[%3S<z!wl&z!wl&!}X9<xQ<y!}>-3S<{!s_&{!s_G\!sZ%|!sZ&|!'+G+!sZ=]!sZ%}!sZ&}Q!|N%!sZ@^!sZ%!#E=%<~!tjG_!sZ$=!#EH%=0!{f0!sZ:`!sZ%!#ES%=1!t61!#=X2S=2eQ=2eg02^e!#Ge%o!wu6!',h$!wu+j!wu&!#8#21[Q3W!s=6!,Vz%!sB8\Q1O!s=6]Q<g!s=6^!sk9_Q3:!s=6`!sT%!#9S32S=3eQ=3Q:@g02`4S=!&mr&nQ<yQ:^g02aBS=5Q2GQ6_Q2JO4S=6O4S=7Q1HQ!sU3Q!sP&[Q6UQ6VQ2]O3S=8!s^&9O4S=:!s^?^!sP&;O4S=<!sP?f!sP&=O4S=>!sP?m!sP&?O4S=@!sP?_Q4cO4S=AO4S=B!tLA!sP%CO4S=D!#6%$=!s'$FO2S=GO2S=HO2S=I!$_#$!zX%3>O2S=JQ!&`M$4yO2S=K!#Ta~!#Ta4!&d:&S=L!#Z>I=M!#Tg27gO2S=N!#ZB5=O!$aO/VO3S=P!#RR-S=!$aR~!$aR/!%9M&!%G\'!%MN&S=R!#U+SI!#WT%3O!%6Z$S=S!#Zm7!$aZ+!ur$T!#UF1!#4R'!%TO$<y!&e,$=U!&e,$=!%Yb$Q1cQ=U!t;,O2S=Weg02bNS=X!s\$_O2eQ2Gp-0g02cYS=Y!zX&=6O3g02d6S=Z!zy-g02e@S=[!sL-S=\O4Q!sv%=\O2n01!,0p$20101eQ=7eQ:@Q=:Q=I!{%,7Q!tq+39Q2]!tq&!{'~!{'6T!#\faQ;{!&ru$!#ZC6!zo1!zl~!zl5!&xo'2]O2!zt2!zqXQ;{!wj,!ub7!z_FUO2S=]!vN&!z\']!s},O2e!y\'8!zT+Q!zO,9O3Q!zJ0Q!zE,9O3S=^!zE,^!zE6:!zE%<Q=H!&G10!%:$$IQ7X!}I&_O!%Mm&!#6p+CO2Q=_!#wk-!#uC2!$jIO!$j&D!$ic[!#qHE!%Wm,!$j5-!$iJf!s+$!$iB9;_Q!$h9+R!$h9'!$gpg8Q;bQ!$g%&!&N8/ifjfm!#6H$!$g%D!t{,!$M5$!$ph/!$pI'=`!sE&!s/8!~<&!#AR&!y+N!%^W^!$fT^R!&[v^8U!$eA^;e!$e%Nc!#4y1O8!zplB012Z!x|<1Hf3Q;fO2S=a!$$[$!$cu&7!%n;$!&W_'f9Q!$cM&;Q!$cB$IQ8a!#680!s+;!{ZJ!s+$Z!$c6'46!%]B,!{c6fq!{e%=!#7K1!&6|'!#7S4]O2S=b!%Xa$!#7S'b!'#N$!#7S06^!#7S6;!#7S=;O3S=c!#7S+c!#7S5<!#7S$>Q=!#7',80O2S=d!vo$!&xM$S=!${dR<!}z+f!sE'!&r\3!sA+!sJA!~F+S=g!#L}0!~QO!%jkC!${}[!%jI\!$Ryf!%jI3=hQ8P!#3-[!#CUF!%}^'=i!$~-^7?!$~-0!tIF!%}B44\Q8SO3!'3/$=j!%}?$=k!tp+l!#4knS=m!{g99xQ1HQ98!&EW&!$QN%y!$Pu1!%k&,=n!$P&-Jf4O2f8!s7,!%|A%4O2S=of:O!$~]+!$Q'$f5Q7}O2S=pf6O2S=q!%|/$=r!#5SlS=sf0Q8bQ4k!#>2,!%{8&f<fifjp+02V!&eB5S=t!#>5A8@!#=Fo!%ryD!&O-[8U!~%G!&PD+=uO7S=v!#=>\7@O7S=w!{~J!{r$=j!&,C+!#S=+x!#=O~!#=O1!#=E&8]O2S=y!#=H'4!&MN&=z!#=K%iO2S={Q!$z1&4!&lB$=|O2S=}!#;I&q!'Ev$!#=cw;u!#=f%!%t#0!{<$ifj!#=\%!{<%=S=~!#=d1!#=\5cO2S>0!}9%>!+_A&cQ>0!u<,O2S>!#=b+f!#=b6=!#=b==O3S>3!#=b'>3!#=b5>!#=b$@Q=F!%u;0!#N7&9K!#=c$>4!#N7-;6Q>!$?[%Q;wQ!$6u,l!$6uo!$6V,!|^AY!#SN\;z!wA%f1!%zP$4!+_c:!$7,$l!$7,3!%tx'!xS5aO2S>5!#C10>5!t6,!#C1,m!xM7?!xM>?O3S>6!xM,6!xM6@!xM%BQ=EQ!%NS$=JQ=K!#9&'!'fZ$2S>7Q!+sZ%2e]S>8!t@+2=Q3>O1S>9!%^{$4cO3S>:!#[S&!xDY!&]tD=LQ=R!x6E!zh,4v!uJ%=NQ=!+zR0!'QM%!#H4$!&r{0:@Q>7Q>:!'XJ8Q!'XE3!#Lm?dQ4ZQ9w!#B7&!u-:Q>7!'W5&!s+$Sg02f]S>;!w8+3>Q1^Q!#dq~!#dq57eQ7WO3S><!|VVS>=!#]%27gQ2d!|Z<S>>!#]+1!wH%g02h2g02h]S>?!#pV'1^!|I&!'Zs%2dO2S>@g02i7S>A!#od%>?Q7:!%$%$i\!sb,!sZ&!,Lt%!'dw'>BQ1^Q2d!s?&!sy%CO<!xrb!&EI$W!xrD@!xr'!$YQ%SS>DQ1=!}K'>g02j>S>EQ1<f0O2S>FO2S>GQ1MQ>FQ1cQ3>Q7;O2S>HO2O2p+025f1g02jhS>I!sm+Q!sh%!ug$JO2S>K!sh$JQ>HO2S>LO2S>MQ1HQ!s?+!t%%!v,%N!#9w$Og02kOS>PQ>KQ>L!sR31Df0!xu$3Q2dO1S>QO2S>RO2g02l8S>SQ>KO1Q>!%+s$DQ1M!sY/!s4$!x,$SQ1Mf1f0O2O1i2^1y!sH$^!sN%S>T!u,$J!wv&!uD%UQ>HQ>Rg02lVS>V!t/'!s%/c!t;0!s19c!sS&!t%$g02m<!s7%g02m_Q1c!td&4O2i2_1m!s]$_i2`1n!s1$`S>WQ3>!s%$!tk$!&@w$;Q>Qg02nC!#wD&!s%$7:!zd$!tW8<E!sg&7:!-%k$!sI'!zg$>CO<S>XOBS>YO<O6f0O4Q>OQ4AQ4CQ4GQ4HQ!,2V%?O2S>ZQ!,2K+!$;d%1JQ4<!#AR0S>[!,1f%!,26%?!,26+!tM$HS>\!,20/!sh0!sF$]!uR&!|I4!'\i[!|r@e!#Qw0!sSA^Q5cQ><!#4}&7!#9nB!#6%@\!#R$0>^!tLG4n!tL+S>_!#G|HS>`!yJ'!#?:$cf0!#sD$>!%OG$!+0c$cQ>a!}c&!$@2+I!'[}%!&+Q$x!#og7TS>cf0!~}&7!'Q5$f5!#@g&i2a7!,75$!s7%ai2b!s7&!#4]$bi2c!s7&!'\6$ci2d!s7&!&+z$di2e3Hx!#5<$eO2i2f2Hx!uS$f!{=%O8!$/q&=WQ1HQ!#?h&Q!#?c0=VO1g02nhS>!+7@$3!'p]%!#?r%!#Ay%!#AY/6_O4!#B%4A!#B%=AO3S>e!#B%+e!#B%5B!#B%$D!$NH%1HQ=dQ=e!#B%'!+$8$2S>f!u?880O1S>g!#A|-h!#vQ1!s%%!#]t2!%QX'!'2C$x!'2T+pQ9QO3S>i!#^u&>j!s[&!s/+!sm+!s85!t059L!sw$!sr&k!tX=i!sN/l!t0'k!t0<!sA5!s\P!sS+!sw>!s\k!tp8!#ay2!s$[!#bYo!'+ND!#H&:hQ9tO7S>m!#_jZf!#mk^=iQ=u!sdE!+$4D=lQ=x!'$9_O!#_v29!$3~$nQ9zO2S>nQ1Hf6!#mI$9<Q9a!#OI+!&[|&9d!#O-%!#VpC!#Vv=!,1O-!#^h-!#VT/!%N[/Q:@Q>fQ>h!#L%f8TQ4ZQ7U!#F5Cf!#L%0Q!#K|,80Q1^Q!#`P~!#`Pz!#_\D!#_=Qk!#Ma%o!#uf~12ZS>p!#_@>=yQ=zQ={Q!#^_+r!#>k%q!#^buS>rQ!#^50Q!#LB-80Q!#L3$s!#L3+80!#L3%t!#L3,Q!#L-'80!#I^%u!#K|&tO2S>vO2S>wQ1HQ!s?+!sr%!uR%x!#K|$yQ>PQ>uQ>v!sM3!#Kg$zO2g02oHS>{!sM$uQ3fp-0Q>uO2Q1P!s1%Q>uO3eO3!#L+=!#K_'>UQ>tQ>zQ!#KO^>WQ80Q80!#J#%!'lu$P!s1%Q80O3e!#Jw$Q!#J#$|!#J#+y!#J#6!u`$}Q4BQ4!u1%JQ7}!#Iw2~!#Iw0Q!#Iw3?0!#Iw/!sh0!sF$1Q>ZQ>[Q>\Q!#J''1!#@Z,!&zV/!#x2'?2!sE4l!#?>,?3!sE&!s/,2!s8=2!sSF!s\}!tpY!uNv!$-\1!s$c!#9E+!&i?+!%Us14!&VP:!#Obv!#wp5!&UH$UO2S?4Q!'aH+8TO3S?5!#P9S!t&%?5Q7W!'40'!#@:D!'LFD!'H[~!'H[>!#]$$?4!uyH?4Q!&{H0!t`+>_!#:][WS?6Q!#5a/!#R0%Q!#z2$3!&w8$0!'`]%S?7!#R?/?7Q2dO2O2!#{Y'4x!&ye,1!s?$8[Q>nQ!#{L07!sI%7!$WH%!#Ry%5!#|/$Mf6Q9;!#C=G!#;K6WS?8!+D`'sp!#SN%9!#SN%7fDfqfr!#C<$!&gt-a!s+$b!s+$c!s+$di2g!#S>%!%4T$gi2h!s7&!'4=$!,]b$e!#[S%!#SB3>!uO$!#Q%9>1O1Q!#S=$2}!'d[$!#S=?f!#S=6C!#S==CO3S?9!#S='?9!#S=5De!$^>3g02on!sx/5mQ:!s{&O2S?:Q=6Q5mQ?:Q=9!s/';!s/'=!s/'?!s/'A!s/'CQ4JQ?:!#5W2S?;O4S?<eQ?<g031=p,2fxQ1Sg032OS?=Q6=g033nS?>Q5mQ1?Q:\O1Q7NQ:\Q6GO2!s<6X!s<8a!s<8h!s<8j!s<8p!s<8r!s<8t!s<8vO2Q4J!s<'!#8\6S??Q:_Q<\Q?;p+031Q5nQ5o!$]]2np+02m!$]]'lO6Q5rQ1}!+pC%oQ21g035;Q6WQ23O1S?@!x9$\Q5v!#kE$!s4%6WQ2B!s4+:Y!sK-]!s=+5vQ1^!s40_!s40`!s40a!t',U!s/'@!s84WQ1J!tT0?!s4,a!st,5|!t&/5}!s40~!s4/60!sg,h!s/'j!s/&:W!s8't!s8'X!sS<6v!s/'p!s/'r!t6-;!tD0<!s40=!s40>O1Q4J!xY%3!s$aS?AQ5mg036JS?Bg037VS?CQ6cQ6eQ1^Q6!&Iz%?BQ?CQ!+d3'6\Q6GQ6WQ9?!'wC&2O4!}A$B!tc%S?DQ1ZQ<!xs&<FQ!$zX'!$zG'!$z6'!$y}'!$yl'!$y['!$yJ'!$y9'!$y$'!$xo'!$x^'!$xM'!$x<'!$x''!$wr'!$wa'!$wP'!$w?'!$w-'<Z!s/&!$f6-:y!$f6<!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=85w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!wM962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=%!%#:L!s$cQ5mQ=5Q6_!s/&=8!s8'^!s/'f!s/'m!sS36fQ4JQ=5!#3`&E!s~1!#?-$=5O2S?!u[$!s4$!+k<%!ur$!s=3f!s=6^!s=<_!#50%F!$UZ,?E!tH&!s%&\Q1DO2S?GQ<EO2S?HQ:\O2S?IQ:^Q!s4$!s/$GQ<EQ:^!sV%!+kd$O4!#m6$6v!tL&!sYD:!sY+t!sYJ2^O4!&vo$6r!sYJ1J!sY+p!sYH]!t4&!tg$j!sYJ!t4-h!sYJ!uu%!sY$a!sYHUQ6V!tg+X!sYH@Q3=!sY+G!xm&I!#<\79S?JQ:>Q3fQ:[g038bS?KQ4L!&j2$2S?L!t/$!s9+Q!sU$O4S?M!#[/$?Lg03:1Q1SQ?=Q6=Q4cQ?>Q??g03;8Q1}!#C=$g03<JS?NQ1DQ5nO2Q?;O5Q!&kB&8Q?MO3dQ4dg03<jS?OQ16!/%q$6!++&$!&c$$6f2O1f1f0!&o5'>E!&~h$!s/%1O2O3S?P!#Ly$!sI,!%Sh$!s/$0!%t#$!ss$3O1!sA$!,3Q%S?QQ?P!sB&4O1!t$$!sB&g03=H!1%&$O3f0n20!#JT&12!s-%0i2i2b!#Lc$ii2j2b!-+s$j!s+$`S?RQ!uM4?QpB112!/&Z$j!s+$`S?Sf0Q1<Q20Q2=Q1}O1S?T!$2,&}!#_E'>E!sK%!uO$Q1<Q?TO2O3dO4i2k1!+l}$kf4f3!u+&L!,8o,Hg03=lS?U!%'G%2!$~P5o!#Gv$!#Gq&m!%'G&?Vg03?7Q?JO1S?W!wR%HQ!-Wi$2GQ!0s#$3@Ag03AOQ:_g03B]O2Q?!%>b$2JO3S?X!&h@%29!wc%S?Y!&m^$34f!,8+3!u#%CfS?!#O<%30Q?VQ?!}4$!,;#132!#Ib$3!0yd$!s@'f0!&iP%!u5$E0!u5&[O2O1g03F8S?\Q?V!s_$g03GE!sG&]O3!sn$!#Q6$!#R2%2O!,Q|-HQ!vf+3!vf53!#K?$!vf+n!vf+^Q!v\0!v1+!v$+5!v$8Q!u{+1Q?^!u{:3!u{&1!u{:^Q!uq%Q?\Q?^!ss&!ub9!,?>H35!t@&!si%S?_!,?AN34!,?A832!,?A'31!,?A-3!$;-'!,?A9!w='!{&&!,?AI37!zJ%`O!,OwK!xo15!xo62!t~$!tg,!xo+a!xo=!tP3!xf03Q?a!xf/?_!xO5a!xO/a!s\&!xO3!u106!u163!u6%!u1'1!u1+bQ?Wf1!u15!vg+8!zzB4Q?b!zz:6!y`&4!zz11!uQ'b!uQ/b!ss&!uQ1!zrJ9!t8&7!zr&c!zrP8!zr:6!zr,5!zr05!zrC4!w:0!zrK;!zr%d!zrL!xa+8!xa65!tW%!ta'3!%7o&?Wf3!x^69f6f1O2Q!tM3!x[07!t>&9!t>66!tC%!uy+!yy+e!{I0c!xv+4!xv'e!xv/e!t6%!xv4!t}4!#f&$!vX%<!zcB8!u-&:!u-67!u3%!u-'5!u-+f!{=::!z'&8!{=15!uE'f!uE/f!sP%!uE0!{;J=!t6&;!{;&g!{;P<!{;::!{;,9!{;09!{;C8!vL0!{;K?f!,OJN!xR29!xR->!xRB;!xR&=!xR6:!uW$!u@,!xR+h!zZ0g!x;+8!x;'h!x;/h!t6%!x;2!tR-<!tR&>!tR6;!tW%!tR'9!tR+i!y~:>!xn&<!y~19!ti'i!ti/i!sP%!ti-!y|JA!t4&?!y|&j!y|P@!y|:>!y|,=!y|0=!y|C<!vJ0!y|KC!y|P!wv+>!wv&@!wv6=!t\%!tf';!#6>'!yG-j!w\+<Q!'3Z,3A!sv6>!s{%!u^+!xn+k!x6/kp!wR$!x60!wy3B!wy&@!wy&l!tT+=Q2=!#j,%mg03HNS?nQ?n!sS%>9g03IVS?oQ1^!-QJ$K!#df'2S?pO2S?qO3Q>gQ!sJ%!u82?!u=%!u8'=!,-@02!u$+S?r!$,/+!vG%!tq2!vG+B!vG6!t53!vG+sQ?@!vG+s!uK%?D!vG>!/~@%3A!|P1>Q?mQ!v7+AQ>9Q!un@@!td%!t_'>!un;!z<%ef0O1Q?rQ?RQ!#Oh'4Q?m!$ZN&3!#O`24!#O`+m!#O`%!#O[$!{L&!1HZ$23Q1~Q5M!s2%O2dO3Q?mO3Q3nQ1=Q?m!sQ$!uy3E!uy&C!yB&t!u|+@f0!u{,C!u{'S?u!u~<B!vM$!u~+@!u~4S?v!v%&i2l1b!xq$lf1Q24!/$T$!tk3!-3+%3B!wf1?!vN$!ti'B!wfDA!wk%!tf'?!wf;!zK'!uz-!t8'!uk/h!y+%!$_W'!{@0w!{@3!ss3v!zL<F!ud&D!wQ&x!s`+A!ug0D!wR,y!te3B!$a>,?z!z:;wg03JSS?{Q1DQ?zQ1D!t\5!0#x%3E!wB1B!tY0E!wB4!#Ym%!tC'01!-0k$!#8,&!tn,3S?|fK!xd+!ud7!uT-?|!s}/+038!/8MM3E!#9z7!t_$!0%C'p!/5D,!{0'!yM&MCO<O;g03Jo!tAI,3HLbp,3HFS!tE,+03F!tJ+E!x7%!tJ7!|Y1MCQ3>Q?pf0!$nSH!$\MA76!%R`+!$n=E!#44$aQ>aO!+b6%!,@V7L!wSK!yM&F!yM+!w^7!v:1Q?p!v9<!w]&LE!w]]!t`&G!|b,}!tW+F!t\$!tW7D!t\-!wj$80!#@T/E!{M/~!x&/!$b&A!x,?=k!,Fl27^!%$t$!'g_2\Q7>O3S@!'gN$!x\G!s+$!+g~2!$4t%0!$4t$1!$4t%!s?%f1!,Fo/Tf0!#5g/!,Fv'!s+$T!$tU%,1KO!,JMU!$SKZ!$<^@YQ4ZQ@0!$94G@0!,N21!$wcF!,TI$!${|%Tf!#]_+2S@!%ek%@!,mT6Q!,TQ1N!|lNQ?}!#63,~O2!|r:F!#HN+EQ27Q?~!#H<,!{O>!}$&MWS@2!#J\F!-<j%3!-<jT3!-<j93!-<j+3!-<j/3!-<j,S@!#J\9Gp!~6+!#J\M!-<mKfEQ@2!v,>!06N%3I!#<C0FQ!1c{'!v>M!06_93!06_+3!06_/3!06_,S@4!v>9!v9&!xh$!v>/1HQ28fF!#qW+=Q29fF!'[Y$@5Q!1cP8FQ2>O2S@6Q!1c00FQ2AO2S@7Q!1bE+!wF79fH!#U7,!07pC!#?~+H!#7u'@8!{v,!v$+F!v$/9O2S@:O3S@;Q:@!wz5J!wz&H!wz1EQ24Q@;!w{RIQ@;!w|8G!w|,FQ27Q@9O4S@<!wj7!we&!}O$!wj%S@=O9S@>!wp,E!wp2!-NM$S@?!wp,S@@!sI3!ws$A!ws$S@B!sA0!wv$C!wv$S@DO2S@EO2S@FO2S@!0&?+!uT$!1gG+@H!x>3G!x>-L!x>5S@IO2S@JO2S@KO2f3Q:@Q@>Q@K!wa$!#5]I@;Q@=!1f2&Q@;O1S@L!s4$sQ!#Bg$IQ@;O3S@MQ1u!u&'XO3S@NO2S@OO2g03N1!t<L!x?9!x+-!#6P,!x+5Q@=f0g03O=!sl2!sq+!sv+!sy-!t%,!y2+!t10!t6,!#7j+!+aQ%!#E+$fQ1!t1%O2!s3&+03G!s3'Q@<O2Q>B!#QK&7!sL+,2DP!sY/E!s3&!t:%!s3/!t$'!#3Q%2OPO>!x?$LQ@Og03PbQ3ap!|i$@;p+037g03R:S@P!s;&8Q80Q@:Q!s7&!s<%3>Q?qg03SK!s6$O1Q!$_o$!%+q2:Q?NQ1@Q?qO2S@Q!#@#&Q?{Q<EQ@QQ<!'jC$!%+{,2O2S@RO2S@SQ1MQ@R!sr+!%$C$S@T!#3t'`f0Q1^g03TZS@UQ1^Q?pO2S@VO6Q>Mp+02Pf2!$a#%!su+>HO2S@W!#5D$!s<,!%,d$@XQ>PQ@SQ@W!sB-RO2Q>SQ@S!%,??>TQ@RQ@R!wu&!u;%Y!%+r$Q!%&3,@X!$_2/>}Q>~Q?0Q!$]~1>`Q!$|3,:O2S@Zp,1Sf7O!%=w-!$O[5!s+$g!s+$!$OE,2!$OE&!$OK%!#C~%=MQ!%v/030!t-0QS@[Q3n!wp$!$7y$IQ@T!$f_%012!/#p%Q>=Q>>!%t'-!sn3Q1IQ>H!s_$eQ@QQ@VO6S@\O8!yR'!$f81!yR+oQ1^Q@4!yQ$!yW1!sG03O2S@]O2!yj,80!wK&^!y`,!t$$!y`'_!y`2Q!y[%@3O2O6Q>w!yX2!sm'>tO2S@`!yX&!s<+!$g@$@a!yX$^Q@`!sB-zO2Q>{!s=$^!$g0%@^O!$g0&!s=$!$g0E!yu%@Y!$g0&!$ev+@a!yjH?6Q!$VX0!yi'f_p!0D'&N!$VWG!yzQmQ!%S~@Vp+01Dp!0Pj%30!%T+6@b!zE4_!zE6pQ>r!%L~@!t:01L!t?-=!zn4t!zn&!z$%@!}<$c!y='9O2S@dO6S@eO8O5Q:@Q@MQ@Ng03V0S@f!#;/+!#6C'!s:+!#6F,p+033Q@[Q@\!uX02ZQ1t!#5Q,!#Zi$`g03WDS@!1=0&!$>Y%!yK$O2S@hQ!'ox$1DQ1Y!$;m$5mQ!s=0c!s@&2Q2?!$9f$@h!$@}%@i!%=Q$!#X7d!%4;%!#X7MIf0Q>aO2!#X3<!,A#$S!&-A$@jeQ@je!txe!%E&%n!txNQ>bQ4u!tyBQ>HQ4jO2e!s2&2OO2eO7!xF-;O3!#5a'O9Q@bQ@e!xq6!#4b+!xq&Q!xl,@i!$u=$!%1_:g03XXQ8;!$ol,;!+j;%=!#4^$!%,p&!s/~!s/[!$n,MS@l!$~8M!$jo~!$joC9WQ7f!&kPM!%gI19Z!$nA+O!$~:0!%,u`6Q!,,O'=o!$i>$If4!#\r%=pf4!,L@'!#JM'!s+5!%,V:8b!#7&&Kp,1S!#8@/,2HK!+ut0!~G'80O2S@meQ@me!{H6!xbP!%4`f!%4A^!'5-/!#4?@oQ4ZQ9q!xLpxQ9:Q!%38&!+i%$!$nw%!$p;&!#bH$4!,Qu0!%S,$9;!xcX;u!#=}<!xc8Q>t!#61,t!#611!%'V$3eQ@cQ@dO6O9Q!%+-'1YQ>F!#`_$>FQ5;O2O2g03YDS@nQ@]!#W:%J!#p:,f1Q@n!#<m%JQ>9f1p!$FO$f0O2O5O5!#@W/@Ne!&M3%:@Q@GQ@JQ:@!#U<&@F!%BP%!#T\,!/<D'2_O!2=^%@oO2S@p!+8N$@q!sW83w!sR&rO2S@s!+7,/@t!t2;3N!t2+uO2S@vQ2=Q3pO1S@wO3S@x!s_;11Q3MO1!sd+yO2S@z!sd$rO1S@{O3S@|!sd>2[!sd-}O2S@~!sd$!+KG'SA0O3SA1!sj>1k!sj,A2O2SA3!sj$!+EH'SA4O3SA5!sj25DO2SA6!+;T$A7!sD3BO2SA8!+<;$A9!sD3>O2SA:!+=F,SA;!sJ3GO2SA<!+<;$A=!sD3JO2SA>!wh0A?!sK3@O2SA@!xa%AA!sA0KO2SAB!+</$ACO2SA!uF$EO2SAFO2SA!tM$HO2SAIO2SA!t>$!s[$LO2SAMO2SAN!$$6%!z34[!vo+OO2SAP!vC&Q!z}$qQANg03ZRSARQ1=Q@p!$'w/J!$'w5!#f3%!#X,'!$'w&ASg03[0SATQ?AQ@o!#Nd$Q5Af!s4$!%]p$=Q5AO2SAUO6Q@q!$%C%5AQ1!-py%f0!v?$!|y$lSAVQAU!uL&5A!s@$eQ29fF!t,$f0O6i2m1ApB212m!uF$tQAMQ!uA&s!uA&ASQ!tb&r!tb&!wo+f!s;$!ti'!x-,2SAWO6Q@!+^Z$!s@-!tw/!x]-!t~'XQAW!wL'!sY+!sN-!u4'r!u4%!u/-xQAL!u/'v!u/4u!u/&@wf!s4$!u$'@wO2SAYO6Q@!+e:$=Q@w!tr/@w!tk'QAY!th&@w!s=$!tZ'u!tZ4|QAK!tZ'z!tZ4y!tZ'{f!s4$!tZ+{O2SAZO6Q@|!tZ'{!tZ0{!tZ,Z!tZ'{!s=$!tZ'y!tZ3A1QAJ!tZ'~!tZ4}!tZ&A0f!s4$!tZ'A0O2SA[O6QA1!tZ&A0!tZ/A0!tZ,[!tZ&A!s=%!tZ'}!tZ45QAI!tZ&!#4F$!tZ/A2!tZ'4f!s4$!tZ+4O2SA\O6QA5!tZ'4!tZ04!tZ,\!tZ'4!s=$!tZ&A2!tZ47QAH!z['9!}a&DO2!s~/5E!zW,]fdQA6f=Q5DQ3f!$[6$Q5DQ5mQ2FQ2A!s/&AO!s8'<!s/'>!s/&!#9X+M!#3W%!s?&@}!s/'o!s/'r!su'2!s8'u!s/'yQ4JQ2F!#IA:SA^!#Zv$O6!u]$9QAG!u]3B!u]2C!u]'fvQA8f=Q5B!uZ-BQ!sy2;QAF!sy3>!sy1!#8Y+!t#&~QA:f=Q5>!t#->!t#3=QAE!t#3G!tz2H!sy+nQA<f=Q5G!sy-G!sy3?QAD!sy3JO2QAXffQA>f=Q5J!sf-J!sf3AQAC!sf3@O2QAVfzQA@f=Q5@!sf-@!sf/!s]2K!u@2L!u@+eQABf=Q5K!sp-K!sp-!%0a0!s$,!|Y'P!|Y4!0El$1Q5Ef!s4$!#92'EO2SA_O6QAQ!#92&EQA]QA_!#8t&E!{]$!|F'O!|F/O4!#C+%eQ:@Q@@Q@E!#3`&?!tQ32!/[<$1!#qW&f!s9$!#8w+!#ql$2SA`O6Q@@!#8u'!%+5$!ya0!#r?%!~@'`!#8n'!sR%!sG+eQ@5!#7/1BQ@D!tq'A!tq4>!tq'@f!s4$!tl+@O2SAaO6Q@B!tg'@!tb0@!t],a!t]'@!s=$eQ@6!tS-!tJ&C!tJ4A!tJ'Cf!s4$!tJ+CO2SAbO6Q@!zw+C!tJ0!}d+QAb!tJ'!#tx$eQ@7!wt/!#H2'HQ@Ig03\:SAcQ1SQ@8!#u,'!#_4%!s>$!#_/$!s@+!#_8'?!+%&~!+%&0!#TF$5!,}~&2^O2O3SAd!&'y\!/db-2^O2SAe!%zI9!+%K1!#O4&YQ7qO2SAf!#cF$SAg!#b?6XQ1IQAf!#_6$Ah!#lI%1YO2!#e+11!$5KC!$2>9!&D4[!/l='Q>^!#S>,!swW!wO%!,-1O9vQ7W!&91$!/mn+!x1I!$7#&!+3z+Tf0!+A1$A!&NO$!,x9$!%D^'AeQ!,QB$=O2SAj!#T@'Aj!#T&$5!,+w0!$7632spfVO!#py02XQ!x=%>H!x=&!#bF+=Q55QAg!#bL6!x~'80O2SAk!x~$_!x~=!%SG79N!%S$&A!%hp&!s/k!,Mi'!%m$/!,NX'A!,;d,>i!s:&n!sY6!tz&h!tz$!sd+!,;P&!sY+!s86m!s8,!#bzM!#];M!|?XU!|?1!#b-E!,O-d!twW!/s]$!&OFf!uc,!+#7]!t]%!'{Af!t]3!vt~!vt5!,Tu%!,y0f!y+'!+#7&!,R;F!,PSa!#7C%!,OkO\!#7C8!#dTRQ!#4t'!'zo%\Q!#7H+2O!$:n&!&Q^$9!+Ql154O!-:/159!+Eb1!sI-!sq/9!+R_1!,P',Q!,P'&=oQ=|!sJ+1cQ8W!#wW$=r!#8n$>qQ8WO!#kQO!$I6+!#9&%!#ec27!#993k!t9$t!#99+!#eN%=!$8a$f?f1g03]Nf1QA^Q2IQ4df0O5O2i2n2Hr!w,$!&3K$0!#Iy-i2o3HB!&;f$oi2p4HBT!%qo$p!s:'q3Hms!s3$qi2r4__r!$#^$r!s:%!s+$k!s8'0!sL$s4Hinv!s4$s!#fC$n211100001012!s/$0!$&-$ki2t3Hf!sa%t!sSEu2H!2zE$u!sRC!s+$2!sL'0!sL-123000i2v1!z[%vi2w4Hso!u<%wi2x3Hf!$&A$xi2y3Hv!s3%yi2z5Hpin!v,%zi2{4Hsc!vN%{!s+$>i2|2V!#yu$|i2}4Hex!vh%}i2~5Hbas!tB%~i303HmlpB2130i313HfPpB0131i323HfS!s3$!u6,0!v0:333_H!s3$33!uc7!sS143HFf!sS$4!sSE52_H!sR$5!sR?2!sR$63P8'!uC$6i372P2!s_$7i383P19!s3$8!uBE93P11!sS$9!tmE:3P2!t5%:!yND3;2P8!sR$;!sRE<3P2!vp%<!sSE=3P1!t$%=!u%E>2P!v&%>!sR=i3?4RODF!vk$?i3@4RODS!s4$@i3A4Hst!yh$3Ai3B4Hsda!s4$Bi3C3Hdo!s3$Ci3D3Ht!z%$3Di3E2H!s2%Ei3F4Htt!wq%Fi3G4Hsp!s4%Gi3H3Cml!to$Hi3I6Celems!s6$I!x'EJ5C!{E%013J!v&EK3Cex!sS$K!sSEL3Cst!sS$L!vX?M1!v'%M!zU$!#6D$!~g%!0nK%!{/A3!#:9$9i3N5Csta!t@%N!uqEO4Cop!sT%O!uCEP3Chm!sS$P!sSEQ3Ch!wY%Q!sSER3CBC!sS$R!sSES3CD!#3y$S!{MET3CH!sS%T!sSC!s+$:!tNC!s+$;!x;?U1C!w[$Ui3V3_H!~v%Vi3W2M!tX%W!uZEX2M!#6G$X!t^G!#6@D!sL$5!uRH<!sLH=!sLH>!w:?!zv'35i3Y2HD!s2$Y!v:EZ4HPB'!sT$Z!sTE[3HS!sS%[!w{?\3HL!#3U$\i3]2MF!sY$]i3^3HAG!s3$^!sf+!|^<_3HR!{-%_!sSC!s+$@!v>+!sL9?i3`2C!s2$3`i3a3L!{3&ai3b2R!yq%bi3c2H!tE%ci3d2SL!s2$di3e2O!s2%ei3f2!|q&fi3g3HP!s|%gi3h2D!sK%h!tB$_i3i2m!t%%ii3j4reg!#6J$jo").
Qed.

Goal True. idtac "f1 OK". exact I. Qed.

(* [comment removed for export] *)
Lemma call_memset : forall regs m1 m DL HP' BC OL SL,
  memset_run6p ->
  CI m1 m (U FC DL HP' 1 (K - 1) DP BC OL SL MC) -> arr_len BC = 16 ->
  FX regs /\ getr regs 11 = zw 0 /\ getr regs 12 = zw 32 /\ getr regs 1 = zw (addr! (AddrP.f_build_tree + 0x510)) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x510)) : word) m' s6p_rom)
    /\ CI m1 m' (U FC DL HP' 1 (K - 1) DP (arr_fill BC 0 16 0) OL SL MC)
    /\ FX R
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= SP + 144 -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hsp.
  intros regs m1 m DL HP' BC OL SL MEMSET HC LBC (HX & P11 & P12 & P1). clear Hmc.
  destruct HC as (HB & HRC & HAG & MF).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _).
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS', MS.
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS. pose proof Hsp as Hsp'.
  pose proof HX as (_ & P10).
  assert (Hret' : ret_ok (zw (addr! (AddrP.f_build_tree + 0x510)))) by (apply ret_ok_lit; [lia | reflexivity]).
  destruct (MEMSET m regs (S + 2976) 0 32 _ ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MS; lia) Hret' P1 P10 P11 P12)
    as (R & m' & Hms & Q10 & Hfr & Hfill & Hsame & Hgr).
  symex_pc_lit_in Hms.
  assert (Hag : agree_out [(S + 2976, 32)] m m').
  { apply (same_outside_agree_out m m' (S + 2976) (S + 2976 + 32)); [exact Hsame|]. intros x Hx. left. cbn. lia. }
  assert (CELLS : forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= SP + 144 -> cell DPImg.psegs m' a w v).
  { intros a w v Hc Ha1 Ha2.
    apply (cell_agree_out DPImg.psegs [(S + 2976, 32)] m m'); [exact Hag | | lia | lia | exact Hc].
    intros x Hx [Hin|[]]. cbn in Hin. lia. }
  exists R, m'. split; [exact Hms|].
  split.
  { split; [|split; [|split]].
    - exact (BRT_blc_fill _ _ _ _ F mem0 S p PBL HLb HFS ds t m m' _ _ _ _ _ _ _ _ _ _ HB LBC Hfill Hsame Hgr).
    - apply (trees_rod_clear_agree R6p [(S + 2976, 32)] m m' HRC Hag). intros x [Hx|[]]. cbn in Hx. apply MS. lia.
    - eapply agree_out_trans; [exact HAG|]. eapply agree_out_weaken; [exact Hag|].
      intros x [Hx|[]]. cbn in Hx. unfold BuildTree6_1p.GB. left. cbn. unfold dsl_SIZE. lia.
    - intros x Hx. apply Hgr. apply MF. exact Hx. }
  split; [| split; [exact CELLS|]].
  - pose proof HX as X. unfold FX, GB6p in X |- *. splitand X.
    repeat split; lazymatch goal with |- getr R ?x = _ => first [rewrite (Hfr x eq_refl); assumption | exact Q10] end.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [|exact Hr]. reflexivity.
Qed.

Goal True. idtac "call_memset OK". exact I. Qed.

(* [comment removed for export] *)
Lemma f2_blk : forall regs m1 m DL BC OL SL,
  CI m1 m (W4 DL BC OL SL) -> K <= 573 ->
  cell DPImg.psegs m SP 8 (S + 2047) ->
  FX regs ->
  let h1 := arr_get HP (K - 1) in
  0 <= h1 < tsize t ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x510)) : word) m s6p_rom)
           (mkst R (if 572 <? K then ((waddr! (AddrP.f_build_tree + 0x728)) : word) else ((waddr! (AddrP.f_build_tree + 0x584)) : word)) m' s6p_rom)
    /\ CI m1 m' (W4 (arr_set DL h1 (wrap16 0)) BC OL SL)
    /\ (if 572 <? K then GB6p R else GS R K 0)
    /\ cell DPImg.psegs m' SP 8 (S + 2047)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL HC HK' C0 HX h1 Rh1.
  open_ciT HC. destruct HX as ((P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P9 & P22 & P19 & P18 & P2) & P10).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp.
  assert (Vh1 : hv HP (K - 1) = h1) by (subst h1; apply hv_get; lia).
  destruct (Z.ltb_spec 572 K) as [CK|CK].
  - run 30%nat [true] [RVal (EVar 38)] GP6p
        [S; T; SP; E; 0; MC; K - 1; ML; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC; side6p.
    nf_in Hms. rewrite !Vh1 in Hms.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl h1]
      ltac:(split; [unfold GB6p; regsG HR Hfr | split; [frame_cells | fr_weak Hfr]]).
  - run 30%nat [false] [RVal (EVar 38)] GP6p
        [S; T; SP; E; 0; MC; K - 1; ML; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC; side6p.
    nf_in Hms. rewrite !Vh1 in Hms.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl h1]
      ltac:(split; [unfold GS, GB6p; regsG HR Hfr | split; [frame_cells | fr_weak Hfr]]).
Qed.

Goal True. idtac "f2 OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac openGI HG HC RDL LDL RBC LBC ROL RSL C0 :=
  destruct HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL & C0).

(* [comment removed for export] *)
Local Ltac nodeG DL h RDL LDL Rd Vh Vn Vd Vdd :=
  assert (Vh : hv HP h = arr_get HP h) by (apply hv_get; lia);
  assert (Vn : pb DL (arr_get HP h) = arr_get DL (arr_get HP h)) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]);
  assert (Vd : pb DL (arr_get DL (arr_get HP h)) = arr_get DL (arr_get DL (arr_get HP h)))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]);
  pose proof (RDL (arr_get DL (arr_get HP h)) Rd) as Vdd.

Lemma gA_blk : forall regs m1 m DL BC OL SL h ovf,
  GI m1 m DL BC OL SL -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x584)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x5b0)) : word) m' s6p_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ GSA R h ovf n bits ld
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf HG Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL C0. open_ciT HC.
  destruct HR0 as ((P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P9 & P22 & P19 & P18 & P2) & P10 & P12 & P13 & P14 & P15 & P11x).
  pose proof Hcf as (_ & HFf & _ & HfS & _). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb].
  - run 20%nat [true] NoReads GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC; side6p.
    nf_in Hms. rewrite !Vh in Hms.
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(split; [unfold GSA, GS, GB6p; regsG HR Hfr | fr_weak Hfr]).
    split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [lia | split; [lia | nf; vfix; frame_cells]]]]]].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range ML); lia | apply RDL; exact Hi].
  - run 20%nat [false] NoReads GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC; side6p.
    nf_in Hms. rewrite !Vh, !Vn, !Vd in Hms.
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(split; [unfold GSA, GS, GB6p; regsG HR Hfr | fr_weak Hfr]).
    split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [lia | split; [lia | nf; vfix; frame_cells]]]]]].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range (arr_get DL (arr_get DL (arr_get HP h)) + 1)); lia | apply RDL; exact Hi].
Qed.

Goal True. idtac "gA OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma lxor_ltb1 : forall a b, Z.lxor (if a <? b then 1 else 0) 1 = (if b <=? a then 1 else 0).
Proof using Hmc. intros a b. destruct (Z.ltb_spec a b), (Z.leb_spec b a); try lia; reflexivity. Qed.

Local Abbreviation xbits := (GenBitlenModel.xbits t).

Lemma xbits_range : forall n, 0 <= xbits n < 16.
Proof using Hmc LFC PQH RFC.
  intros n. unfold GenBitlenModel.xbits. destruct (BASE <=? n); [|lia].
  pose proof (extra_lbits_bound (n - BASE)). pose proof (extra_dbits_bound (n - BASE)). pose proof (extra_blbits_bound (n - BASE)).
  destruct t; cbn [sd_extra_bits]; lia.
Qed.

(* [comment removed for export] *)
Lemma slen_E : STP t <> 0 -> E <= slen.
Proof using Hmc LFC PQH RFC.
  unfold BuildTree6_2p.slen. destruct t; cbn [sd_elems TreesRod.STP];
    unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; cbn; intros; lia.
Qed.

Local Ltac ceqG :=
  nf; vfix;
  repeat match goal with H : _ mod 2 ^ 32 = xbits _ |- context [_ mod 2 ^ 32] => rewrite H end;
  repeat match goal with H : xbits ?n = 0 |- context [xbits ?n] => rewrite H end;
  rewrite <- ?BuildTree6_2p.stree_Len_dl; rewrite ?wrap16_sx_addk;
  first [ reflexivity | f_equal; lia | f_equal; ring ].

(* [comment removed for export] *)
Lemma GI_auxB : forall BC bits w,
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get (arr_set BC bits (wrap16 w)) i < 65536) /\ arr_len (arr_set BC bits (wrap16 w)) = 16.
Proof using Hmc.
  intros BC bits w RBC LBC. split; [| rewrite arr_len_set; exact LBC].
  intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range w); lia | apply RBC; exact Hi].
Qed.

Lemma gB_blk : forall regs m1 m DL BC OL SL h ovf n bits ld,
  GI m1 m DL BC OL SL -> K <= h <= 572 -> 0 <= ovf < 599 -> n = arr_get HP h -> 1 <= bits <= ML -> 0 <= ld < 65536 ->
  GSA regs h ovf n bits ld ->
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x5b0)) : word) m s6p_rom)
           (mkst R (if h =? 572 then ((waddr! (AddrP.f_build_tree + 0x630)) : word) else ((waddr! (AddrP.f_build_tree + 0x584)) : word)) m' s6p_rom)
    /\ (if MC <? n then GI m1 m' DL BC OL SL
        else GI m1 m' DL (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
                (wrap64 (OL + arr_get FC n * (bits + xbits n)))
                (if stree_has t then wrap64 (SL + arr_get FC n * (stree_Len t n + xbits n)) else SL))
    /\ GS R (h + 1) ovf'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf n bits ld HG Hh Hovf Hn Hbits Hld HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL C0. open_ci HC.
  destruct HR0 as (((P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P9 & P22 & P19 & P18 & P2) & P10 & P12 & P13 & P14 & P15 & P11x) & P7 & P5 & P17 & P6 & P16).
  pose proof Hcf as (_ & HFf & _ & HfS & _). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp.
  pose proof (PQH h ltac:(lia)) as Rn. rewrite <- Hn in Rn.
  pose proof (lxor_ltb1 ld ML) as Hx.
  assert (Vf : pb FC n = arr_get FC n) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (Vb : pb BC bits = arr_get BC bits) by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RFC n ltac:(lia)) as Rf. pose proof (RBC bits ltac:(lia)) as Rb.
  pose proof (xbits_range n) as Rx.
  assert (RODS' : S + 5968 <= AddrP.d__dist_code \/ (addr! (AddrP.d_base_dist + AddrP.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  clear HD Cdyn Csd Cst Cex Cbase Celems Cml RODS RODF HPB'.
  cbv zeta.
  destruct (Z.ltb_spec MC n) as [Cl|Cl].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec h 572) as [Ce|Ce].
    + run 20%nat [true; true] NoReads GSAP
          [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; 0; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); exact C0]|].
      split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr].
    + run 20%nat [true; false] NoReads GSAP
          [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; 0; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); exact C0]|].
      split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr].
  - pose proof (GI_auxB BC bits (arr_get BC bits + 1) RBC LBC) as (A3 & A4).
    destruct (Z.eqb_spec (STP t) 0) as [Cs|Cs].
    + (* [comment removed for export] *)
      replace (stree_has t) with false
        by (symmetry; destruct (stree_has t) eqn:Es; [exfalso; exact (proj1 (BuildTree6_2p.stree_has_STP t) Es Cs) | reflexivity]).
      rewrite Cs in P26.
      destruct (Z.leb_spec BASE n) as [Cx|Cx].
      * assert (Vx : arr_get (sd_extra_bits t) (n - BASE) mod 2 ^ 32 = xbits n)
          by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_le _ _) Cx); apply Z.mod_small; unfold GenBitlenModel.xbits in Rx; rewrite (proj2 (Z.leb_le _ _) Cx) in Rx; lia).
        destruct (Z.eqb_spec h 572) as [Ce|Ce].
        -- run 60%nat [false; true; true; true] [RVal (EApp1 5 (ESub (EVar 48) (EVar 40))); RVal (EVar 42)]
              (GSP ++ [(7, EVar 48); (5, EAdd (EVar 33) (EShl (EVar 48) 2)); (17, EShl (EVar 48) 2); (6, EVar 49); (16, EVar 51); (26, ELit 0)])
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; 0; EXP t; 0; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           all: try (nf; rewrite ?(szwrap_small 32) by lia; eapply extra_read; [exact HRC | lia | lia]).
           nf_in Hms. rewrite ?Vb, ?Vf in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [exact RSL|]. nf; vfix; frame_cells.
        -- run 60%nat [false; true; true; false] [RVal (EApp1 5 (ESub (EVar 48) (EVar 40))); RVal (EVar 42)]
              (GSP ++ [(7, EVar 48); (5, EAdd (EVar 33) (EShl (EVar 48) 2)); (17, EShl (EVar 48) 2); (6, EVar 49); (16, EVar 51); (26, ELit 0)])
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; 0; EXP t; 0; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           all: try (nf; rewrite ?(szwrap_small 32) by lia; eapply extra_read; [exact HRC | lia | lia]).
           nf_in Hms. rewrite ?Vb, ?Vf in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [exact RSL|]. nf; vfix; frame_cells.
      * assert (Vx : xbits n = 0) by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_gt _ _)) by lia; reflexivity).
        destruct (Z.eqb_spec h 572) as [Ce|Ce].
        -- run 60%nat [false; false; true; true] [RVal (EVar 42)]
              (GSP ++ [(7, EVar 48); (5, EAdd (EVar 33) (EShl (EVar 48) 2)); (17, EShl (EVar 48) 2); (6, EVar 49); (16, EVar 51); (26, ELit 0)])
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; 0; EXP t; 0; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           nf_in Hms. rewrite ?Vb, ?Vf in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [exact RSL|]. nf; vfix; frame_cells.
        -- run 60%nat [false; false; true; false] [RVal (EVar 42)]
              (GSP ++ [(7, EVar 48); (5, EAdd (EVar 33) (EShl (EVar 48) 2)); (17, EShl (EVar 48) 2); (6, EVar 49); (16, EVar 51); (26, ELit 0)])
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; 0; EXP t; 0; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           nf_in Hms. rewrite ?Vb, ?Vf in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [exact RSL|]. nf; vfix; frame_cells.
    + (* [comment removed for export] *)
      replace (stree_has t) with true by (symmetry; apply (proj2 (BuildTree6_2p.stree_has_STP t)); exact Cs).
      pose proof (BuildTree6_2p.stree_cells t m HRC Cs) as Cstl. pose proof (BuildTree6_2p.stree_dl_bound t) as Rstl.
      pose proof (BuildTree6_2p.slen_ge t Cs) as Hsl. pose proof (BuildTree6_2p.STP_rod t Cs) as Hstr. pose proof (slen_E Cs) as HsE.
      assert (Vs : pb stree_dl n = arr_get stree_dl n) by (apply BuildTree6_2p.stree_pb; lia).
      destruct (Z.leb_spec BASE n) as [Cx|Cx].
      * assert (Vx : arr_get (sd_extra_bits t) (n - BASE) mod 2 ^ 32 = xbits n)
          by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_le _ _) Cx); apply Z.mod_small; unfold GenBitlenModel.xbits in Rx; rewrite (proj2 (Z.leb_le _ _) Cx) in Rx; lia).
        destruct (Z.eqb_spec h 572) as [Ce|Ce].
        -- run 60%nat [false; true; false; true] [RVal (EApp1 5 (ESub (EVar 48) (EVar 40))); RVal (EVar 42); RVal (EVar 43)] GSAP
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; SL; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           all: try (nf; rewrite ?(szwrap_small 32) by lia; eapply extra_read; [exact HRC | lia | lia]).
           nf_in Hms. rewrite ?Vb, ?Vf, ?Vs in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW; KStatW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. nf; vfix; frame_cells.
        -- run 60%nat [false; true; false; false] [RVal (EApp1 5 (ESub (EVar 48) (EVar 40))); RVal (EVar 42); RVal (EVar 43)] GSAP
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; SL; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           all: try (nf; rewrite ?(szwrap_small 32) by lia; eapply extra_read; [exact HRC | lia | lia]).
           nf_in Hms. rewrite ?Vb, ?Vf, ?Vs in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW; KStatW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. nf; vfix; frame_cells.
      * assert (Vx : xbits n = 0) by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_gt _ _)) by lia; reflexivity).
        destruct (Z.eqb_spec h 572) as [Ce|Ce].
        -- run 60%nat [false; false; false; true] [RVal (EVar 42); RVal (EVar 43)] GSAP
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; SL; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           nf_in Hms. rewrite ?Vb, ?Vf, ?Vs in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW; KStatW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. nf; vfix; frame_cells.
        -- run 60%nat [false; false; false; false] [RVal (EVar 42); RVal (EVar 43)] GSAP
              [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; OL; SL; EXP t; STP t; 0; 0; n; bits; S + 2976; ld] FC DL HP DP BC; side6p.
           nf_in Hms. rewrite ?Vb, ?Vf, ?Vs in Hms.
           blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc bits; KOptW; KStatW]
             ltac:(split; [unfold GS, GB6p; regsG HR Hfr; rewrite ?Hx; destruct (ML <=? ld); f_equal; lia | fr_weak Hfr]).
           all: try ceqG.
           split; [exact RDL|]. split; [exact LDL|]. split; [exact A3|]. split; [exact A4|].
           split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]. nf; vfix; frame_cells.
Qed.

Goal True. idtac "gB OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma g_trip : forall regs m1 m DL BC OL SL h ovf,
  GI m1 m DL BC OL SL -> K <= h <= 572 -> 0 <= ovf <= h - K ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  exists R m' DL' BC' OL' SL' ovf',
    GB1 t MC (W4 DL BC OL SL) h ovf = (W4 DL' BC' OL' SL', ovf')
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x584)) : word) m s6p_rom)
              (mkst R (if h =? 572 then ((waddr! (AddrP.f_build_tree + 0x630)) : word) else ((waddr! (AddrP.f_build_tree + 0x584)) : word)) m' s6p_rom)
    /\ GI m1 m' DL' BC' OL' SL' /\ GS R (h + 1) ovf' /\ ovf <= ovf' <= ovf + 1
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf HG Hh Hovf Rd HR0.
  pose proof HG as ((HB & HRC & HAG & MF) & RDL & LDL & RBC & LBC & ROL & RSL & C0).
  pose proof ml_range as Hml.
  destruct (gA_blk regs m1 m DL BC OL SL h ovf HG Hh ltac:(lia) Rd HR0) as (R1 & ma & Hms1 & HG1 & HR1 & Hfr1).
  set (ld := arr_get DL (arr_get DL (arr_get HP h))) in *.
  pose proof (RDL (arr_get DL (arr_get HP h)) Rd) as Rld. fold ld in Rld.
  set (bits := if ML <=? ld then ML else ld + 1) in *.
  assert (Hbits : 1 <= bits <= ML) by (subst bits; destruct (Z.leb_spec ML ld); lia).
  destruct (gB_blk R1 m1 ma (arr_set DL (arr_get HP h) (wrap16 bits)) BC OL SL h ovf (arr_get HP h) bits ld
              HG1 Hh ltac:(lia) eq_refl Hbits ltac:(lia) HR1)
    as (R2 & mb & Hms2 & HG2 & HR2 & Hfr2).
  pose proof (GenBitlenModel.GB1_flat t MC ds FC DL HP 1 (K - 1) DP BC OL SL h ovf) as EF. cbv zeta in EF. fold ld in EF.
  replace (ML <? ld + 1) with (ML <=? ld) in EF by (destruct (Z.leb_spec ML ld), (Z.ltb_spec ML (ld + 1)); try reflexivity; lia).
  fold bits in EF.
  destruct (MC <? arr_get HP h).
  - eexists R2, mb, _, BC, OL, SL, _. split; [exact EF|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HG2|]. split; [exact HR2|]. split; [destruct (ML <=? ld); lia|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - eexists R2, mb, _, _, _, _, _. split; [exact EF|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HG2|]. split; [exact HR2|]. split; [destruct (ML <=? ld); lia|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Lemma g_loop : forall f h regs m1 m DL BC OL SL ovf,
  573 - h <= Z.of_nat f ->
  GI m1 m DL BC OL SL -> K <= h <= 572 -> 0 <= ovf <= h - K ->
  gb1_ok t MC f (W4 DL BC OL SL) h ovf ->
  GS regs h ovf ->
  exists R m' DL' BC' OL' SL' ovf',
    gen_bitlen_loop1 f (W4 DL BC OL SL) t MC BASE ML h ovf = (W4 DL' BC' OL' SL', ovf')
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x584)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x630)) : word) m' s6p_rom)
    /\ GI m1 m' DL' BC' OL' SL' /\ GS R 573 ovf' /\ ovf <= ovf' <= ovf + (573 - h)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC PQH RFC.
  induction f as [|f IH]; intros h regs m1 m DL BC OL SL ovf Hf HG Hh Hovf HOK HR0; [lia|].
  rewrite GenBitlenModel.GL1_step. cbn [GenBitlenModel.gb1_ok] in HOK.
  replace (h <? HEAP_SIZE) with true in * by (symmetry; apply Z.ltb_lt; unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia).
  destruct HOK as [Rd HOK]. rewrite bt_Dad, bt_heap_get in Rd.
  destruct (g_trip regs m1 m DL BC OL SL h ovf HG Hh Hovf Rd HR0)
    as (R1 & m2 & DL1 & BC1 & OL1 & SL1 & ovf1 & E1 & Hms1 & HG1 & HR1 & Ho1 & Hfr1).
  rewrite E1 in HOK |- *.
  destruct (Z.eqb_spec h 572) as [Ch|Ch].
  - rewrite GenBitlenModel.GL1_done by (unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia).
    exists R1, m2, DL1, BC1, OL1, SL1, ovf1. split; [reflexivity|]. split; [exact Hms1|].
    split; [exact HG1|]. subst h. split; [exact HR1|]. split; [lia | exact Hfr1].
  - destruct (IH (h + 1) R1 m1 m2 DL1 BC1 OL1 SL1 ovf1 ltac:(lia) HG1 ltac:(lia) ltac:(lia) HOK HR1)
      as (R2 & m3 & DL2 & BC2 & OL2 & SL2 & ovf2 & E2 & Hms2 & HG2 & HR2 & Ho2 & Hfr2).
    exists R2, m3, DL2, BC2, OL2, SL2, ovf2. split; [exact E2|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HG2|]. split; [exact HR2|]. split; [lia|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "g_loop OK". exact I. Qed.

End PhaseFG.
End Walk.
End FXG.
