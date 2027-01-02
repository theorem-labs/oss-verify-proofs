(*                   (zlib 1.4): the P twin of flush's 1.4                  (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_6p BuildTree6_7p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_8p () := KReplay.lz_vm "#$^kC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!v?=Z!t;Y4D17b3D6P=BuildTree6_6p2GI!stl7p4HB6p!vK25Logic3and!u/n1p2CI!w:g>!s{+M!wI$bt_upd!z^>Z02C56Stdlib6ZArith6BinInt1Z3sub!sC<2le!s}@1!s`>t!uag9!u\+5tsize!zqn7arr_get!xi82eq!|-p!t;$len!wM=powC9!t>U2E16MemRel4cell!zk\2DP5DPImg5psegsK!#3C:3nat!#4R-!sE7!y+=3add!w6:x00I8!u3U6CatSim6msteps00C!sjV8PropExec4mkstK!#6YC1K!u974True01!#35_6Segs6p7s6p_romC=!#4%i8p3FXG4Walk7PhaseH26O3REGS!{Jg<DeflateState=sd_max_length!#9{;4bool00!{YZ9SymEx2Tac6reg_in!#7Km5CLOBIK!u/A2!y~agetr!uqZ7BitsLib2BR!uk`:TreesRod6pAtrees_rod_clear6p!#48`9!s7$_out!#<&nGB!tda6mapped!w=b3BRH!siZ8DSLayout8dsl_SIZE!soc=p_pending_buf!#6W8or!|t\!vW&;sub_franges!v\b6BR!y,$!unb;dsl_scalars!src:dsl_arrays!#@?p9tree_len!tqd9dsl!xW$AC!#E}7notK!#IcB2!tSZ<!};+Lib9BRT_cells!yha5!sj%!w5p4toff!u[g7dsc_!srj8BRT_descI!#<Ur7!yt$id!#E|h!ve,:toff_!#H:$!#CL;mul!#>vs8sd_elem!|<\!#:n&3SDA!#;`j3R6pK!x%|!#Dv82eq01!tC}2!t%}3!#4M78eq_ind_r!xGc;sdesc_!#3B[!xO79trod_ok!#A%[!z5-TP!sjdEXP!#H_wextra_base!#Bpm;!}e$_rang!s}ptsize!~j&!s}n!#7}%_val!s}n9SDA!uyt9STP!s{&!yhb@!#Fs$_rod_apart!#7{;>pow_pos_nonnegI!#RA<0!sj<:pow!sf&!#MV<list01I4!sj&9micromega:ZM!s1';!t#%!ug$!#cP=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#\F<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#UdA1!sxA=!sx0C!zN<4find!vDE!vgF7!#3>b5tr_lo!slghi!slc8tr_sdesc!unE4!t:Z:!#\>$Expr2zw!#7pk6p8ml!#8lq6p:base!s|t8EXP_span!{R,5Lists7ListDef6Forall02I!#ObY!w&%8sidecond!#W=\!so'c_deno!#VLZ!#az+3mkEC!~@;3app!#:kA2!tPd6NoVal!#@}n3stF!v7eF0'K!x\j1K!#|Z?5Instr;branch_!sX&!~'d4e!#9M$!soj1!v'k5!t`k3!#;XE7!#=6H1!#Cy75False!}b\!#6W-ed!#jS_3rdn!#]}C1!$'X:?!s<26BvBase=bytes_le_to_Z!#4?Z!#]l$<cell_read_a!#H6<6modulo!sF=of_n!sf>9mod_small!xEI5!sp<7add_0_r!#8?B1!#7N`9scs!#7Oi=!t`%_of_rev!#Y473and!u$\!t8,7pins_ok!#I#<prod00I!}~j0K!t7A!#Fx6!#MF:2!y/D5Psatz06!sOK2!tLN!tx7!#N-+3!sD@1!t_K5!sOK7!#DbD5!#>9+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#dy<;le_preorder!z&<:comparison!y?>!sL/!xqL4!v>>3Pol!$9j>1Z03!#8eevv!}dd8vb_goals!va<3nat!#jIh;LmatchModel8pb!#ZE_7TreeMem8hv!#IF\!to@wb!#JGsA!#b'$view_bound'!#F5m8stree_dl!yoe3vf!#8Vd8f!yp&!#9Hdrg!sp$!#MT`6regi!~e$!smh!#=qa7flat_ok!#MS<snd!t1a6sok!t0@fs!#?>d8!wb&!xTe;symex!#[{$C<!{}j!$6|,4stC8!xja9sym_state01!zKbsentry!#A<[!t_5!#Uia3run!x1e!uK$!t_%!z5<6!$:=2!$O:50C!$>H?;bv_unsigned!sPA5bv_eq!}abregs_ok!}Dc_reg!#5cechang!$6K[!so-sr_pi!$01[!uM&5sr_i!#4Wbinv!v~d4s_pc!sia9mem!#N,_!v2+_log!zWA4BvWf!$$S9x01!#~M;tra!wyc6sr_ge!#8Id:!$D-$_sub!$GT~3H2B!$/v<eq!$SI<8eqb_spec!#FZ;7reflect!$Q#o8arr_make!#]@j;".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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

Definition stC8 : cfg :=
  CFG BuildTree6_6p.FB6p [] [EVar 1%nat] [(addr! (AddrP.f_build_tree + 0x6c4)); (addr! (AddrP.f_build_tree + 0x6e8)); (addr! (AddrP.f_build_tree + 0x6bc)); (addr! (AddrP.f_build_tree + 0x728))]
      [AV (EAdd (EVar 32) (EShl (EVar 36) 2)) 3008 4 2 (EVar 36);
       AV (EAdd (EVar 50) (EShl (EVar 39) 1)) 0 2 4 (EVar 39)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC8 BuildTree6_6p.VB6p fuel dirs rds pins pv FC DL HP DP BC.

Section PhaseH2.
Variables (FC HP : arr) (DP : arr) (MC K : Z) (BC : arr) (SL : Z).
Local Abbreviation W2 DL OL := (U FC DL HP 1 (K - 1) DP BC OL SL MC).
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation GI m1 m DL OL := (BuildTree6_6p.GI F mem0 S p PBL ds sp t FC HP DP MC K m1 m DL BC OL SL).
Local Abbreviation HB6p := (BuildTree6_7p.HB6p S sp t MC).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LHP : arr_len HP = 573.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 1 <= K <= 573.

(* [comment removed for export] *)
Definition H2B (R : bvmap 5 word) (bits : Z) : Prop :=
  getr R 23 = zw T /\ getr R 24 = zw MC /\ getr R 26 = zw (STP t) /\ getr R 27 = zw (EXP t)
  /\ getr R 21 = zw BASE /\ getr R 25 = zw bits /\ getr R 8 = zw (S + 2976) /\ getr R 20 = zw (S + 5300)
  /\ getr R 22 = zw (S + 3008) /\ getr R 19 = zw MC /\ getr R 18 = zw T /\ getr R 2 = zw SP
  /\ getr R 10 = zw (S + 3004).
Definition H2BP : list (Z * expr) :=
  [(23, EVar 33); (24, EVar 37); (26, EVar 45); (27, EVar 44); (21, EVar 40); (25, EVar 39); (8, EVar 50);
   (20, EAdd (EVar 32) (ELit 5300)); (22, EAdd (EVar 32) (ELit 3008)); (19, EVar 37); (18, EVar 33); (2, EVar 34);
   (10, EAdd (EVar 32) (ELit 3004))].
Definition O3REGS (R : bvmap 5 word) (bits h : Z) : Prop := H2B R bits /\ getr R 11 = zw h.
Definition O3P : list (Z * expr) := H2BP ++ [(11, EVar 36)].
Definition I3REGS (R : bvmap 5 word) (bits n h : Z) : Prop :=
  H2B R bits /\ getr R 11 = zw h /\ getr R 12 = zw n /\ getr R 13 = zw (S + h * 4 + 3004).
Definition I3P : list (Z * expr) := H2BP ++ [(11, EVar 36); (12, EVar 51); (13, EAdd (EAdd (EVar 32) (EShl (EVar 36) 2)) (ELit 3004))].

Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.
Local Ltac ag_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
      match goal with
      | H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
          eapply (fc_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 4 4%nat ?len (arr_get tt) |- _ =>
          eapply (u32_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 2 2%nat ?len (arr_get tt) |- _ =>
          eapply (u16_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | change (2 ^ 1) with 2; lia | reflexivity]
      end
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
            | nf; symex_read_auto
            | nf; vfix; first [ symex_read_auto | ag_read ]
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

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6_1p.stF] in T in symex_recast H T'.

Local Ltac openGI HG HC RDL LDL RBC LBC ROL RSL C0 :=
  destruct HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL & C0).

Local Ltac facts :=
  pose proof (BuildTree6_6p.ml_range t) as Hml; pose proof (BuildTree6_6p.base_range t) as Hbase;
  pose proof (BuildTree6_6p.EXP_span t) as Hexp.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h2_entry : forall regs m1 m DL OL,
  GI m1 m DL OL -> HB6p regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6a8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x6c4)) : word) m s6p_rom)
    /\ O3REGS R ML 573
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb Hmc Hsp LFC RFC.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_8p ()) [] "#-DHp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005=S1Cg005[p,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2spp,1tp,2FCp,2HPp,2DPp,2MCp,1Kf3f2f1p,2BCf0p,2SLOCg006iS1D!sv%!sg,MCf5O5g0089S1Eg008TS1F!tO?spf5f4g009bS1G!t`&!t[&f3!t]$g00;<S1H!vQ$g00;ZS1Ip,1KQ!s:&O2S1J!u''BCf2!tt$!t]$O<O9Q1EQ1CQ!t^$<7S1Kg00<SS1Lf0O2S1Mg00=1S1Nf0g00=MS1Op,1tO1O2O2S1P!se$KQ1Lg00>aS1QQ1Cf5f1O3S1RO2Q1NQ1R!tY$2!s%@;!wx%SO1!s$1S1TO1S1UO2O2!x7%i201ipB1120!u+%@4S1VQ!x=$@NS1WQ1Cf3O2Q!tx+3!uZ+Q1MQ1Nf0!t_$!yh$XO2O2!u;+Q!u6$!vF%!u9$Y!u9&YQ!tQ/!tL%S1Z!s_$V!t&$W!s_'O2Q1XO3S1[!sD$!t$&f!t5$Nf2g00AaS1\!v2'!{O&]!s6$;!wu%^!tc+!sd&!yo%2Q1N!s0$Q!sH%S1_g00B>S1`g00CAS1af4Q1I!yO$!w:41Q!|\%bO1S1c!v~,dO2S1eg00DIS1fQ!s%7g00DhS1g!sW%hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1ng00EGS1op,1S!tS$1!s%@!uv&pO1S1q!s2%r!xo1sO2S1tO5O2!s$,g00EdS1uQ1>!s%$Eg00F>S1vQ1ag00GBS1wp,2fxf8g00HDS1xQ1<!v211!s%C!vH$yO1S1zO1!s$;S1{g00HgS1|O3S1}f6g00ICS1~O5Q!tS'0Q!tN31!s+-!s%>4O1S20O1S21O1S22!tV>23Q!tQ$24f6Q1~O5!{^$g00JOS25!}u$L2S26!{{%!w`'!u~28!sw/7!s,%8O3S29Q16Q15O1S2:Q1Vg00MQS2;g00N1S2<!t,$O9S2=!wb$PJS2>O3S2?!|,$=g00PjS2@f2f1O2S2AQ2@f:f1O2O3!~4'11r!|f$1O2O2i221RpB0122O2f1Q!#5}C7f6Q!#5x35p,2HP!#5_&Q!#5]/4!#5]8P!~j2f8!~g$2B!~g%2B!~g6!~d2f6!#4'4!#30$!~p15!~p%5Q!~N-_Q1`Q1af7Q1eQ1nQ!{^3!tu<9!tu%C!tu&C!tuF7!tuI!uD$Nf6!tu78!tu8Q!}N-Q!}I$!{o+<Q1}f:Q!|'224!s:&!tU%29Q2:Q!yR'Q!yD%>!yD/!y?,!y:+0!v69;!v6%D!v6&D!v6F:!v6I9!v6%9!v67;!v6:!t71;!t7I!t^$Nf:!t77<!t76!wE>@Q1}f>!wE6>!wECB!}o%E!wHA!uS-=!uSI!sM$Nf=!uS7?!uS8!so:>!so%>!so7@!so4!vB>DQ1}fB!vB6B!vBCF!zaE!u07A!u0%A!u07C!u06!sg4!#4J$fB!sg7D!sg2!uo>HQ1}fF!uo6F!uoCJ!uoE!u$1E!u$%E!u$7G!u$4!s_-F!s_%F!s_7H!s_0!u_>LQ1}fJ!u_6J!u_CN!u_E!tx'H!tx%H!tx7K!tx2!sA-L!sA-!u9>PQ1}fN!u96N!u9CR!u9E!tZ'O!tZ0Eg00QlS2F!tV$!#B#12!#?361!#@o0!#Cs'2GO1S2HO1S2I!#@Q0JO!#@d3K!t:7!s/$2JO1S2L!sW3M!tk9!sO5N!#?9;fP!#?24O!#?2=N!#?2/;!vJ%RnS2OfPO1!s5%THS2Pg00UP!#O}'O2S2QfQfPO3g00V^S2RfP!w:$dO3!}cBTQ1}fR!xo6R!xoCV!xoBIQ!xQ%2KQ2MQ!vD?R!vD5Q!vD>P!vD4Q2OfS!v?$Q2PQ2QfTfSO3Q2RfS!u}1!sP$T!sP/UfT!sP%T!sP,!vM>XQ1}fV!vM6V!vMCZ!|>D2OfV!ti/XfW!ti%W!ti/!sD'YfX!sD%X!sD'!u,>\Q1}fZ!u,6Z!u,C^!u,E!t]$[fZ!t]%[!t]'p,3HLbg00Wc!xi%!xb/O4Q!#75,p,1SO2S2S!s5$op,1Sg00XfS2TO2S2UQ1\Q!#R8%rO1S2VO2S2WO2O2S2X!so/g00YoS2Yp,1pO1O2!sv%Q!s7'!tJ&2S2ZQ!sf'[!|e%[=S2\Q1KQ2UQ!sf12Z!tm%O2S2]!sS&WS2^p,1FQ!#QU+22!sW%HQ18O1S2_!vs&!sN312!#3[01!s214O1S2`O1S2aO1S2bO1S2cO1S2d!#3s$e!#4$'2Q1]!t2A1Q!sU1H!#Th$2fO3!sZ'!v82!|5$O2S2gO2S2hO2S2i!ym>aQ1}f_!ym6_!ymCc!ymEXQ2i!sf$[Q2h!tS>eQ1}fc!tS6c!tSCg!tSE!tJ%EQ2]Q2g!tS>iQ1}fg!tS6g!tSCk!tSE]Q2gg00\a!#6MHi!#6M4h!#6M=g!#6M-S2jfFO<!{M%]gS2k!tB/fi!t9'Q2jO8!sL%_3S2lQ1a!sC%Q2j!~:$g00`>S2mQ2j!#:X&aVS2n!sO'p!sO'Q2P!uA-fi!vI&R!su'T!s7,!zl4!#Uh$b`S2o!vr$A!sl'0O1g00c9S2pQ1@O1S2qO3O1S2rQ!sQ'!w?$1Q!s?%!#V:&31x!wI$!{n&O!#JK,!v$2j!v$+!w34i!w3>h!w31s!vc$Q!v^%!sy$Q2s!v5&mQ2s!#8]%n!sE'p!sE,!vT0j!vC+j!vT3j!vT7Q!v#/l!v#4!uz5!{a>nQ1}fl!{a6l!{aCp!{aE!w;1l!w;=k!w;>j!#>o/!w8-m!#6/$!sr3l!sr>k!x/1t!ws,t!ws/m!ws%t!ws7m!wb+m!ws3m!wsDo!wsH!uW'n!uW9m!uW>l!uW1u!uW,u!uW/n!uW%u!uW7n!uF+n!uW3n!uWDp!uWD!zJ>rQ1}fp!zJ6p!zJCt!zJE!vp$p!vp9o!vp>n!z=0!vm'!si4p!si>o!w[1v!wP/q!wP%v!wP7q!w?+q!wP3q!wPDs!wPF!uA9q!uA>p!uA1w!uA/r!uA%w!uA7r!u0+r!uA3r!uADt!uAB!yi>vQ1}ft!yi6t!yiCx!yiE!vZ6s!vZ>r!y`0!vW-u!#5k8t!sr>s!zT6!w70u!v~+u!w73u!w7Dw!w7D!u1'v!u19u!u1>t!u1Cv!tx+v!u13v!u1Dx!u1@!y@>zQ1}fx!y@6x!y@C|!y@E!vJ$x!vJ9w!vJ>v!vJCy!v9+y!vJ3y!vJD{!vJB!t;3z!t&+z!t;3z!t;D|!t;>!w]>~Q1}f|!w]6|!w]Bp+01A!#R]E!uW/|!uF+}!uW3}!uWCp+01@!uZ@!sn$~!t#3~!t#GA!t#<!vY=p+01CQ1}!sf$!v_5!s=,!vbAE!vbER!sr$!uO2p+01B!uRGD!uR>!so'C!soGE!so:!vAAG!vA&E!vA9E!vAFI!vAJE!u<GH!u<:g00c[!#PQG!#3f++01Gp,2FCp+01F!#3n<!tk$!#3q+fcOG!#O[$diS2xQ1a!vG&!#Zz&emS2y!#r3%2S2zQ2fQ1h!#rG'!$/f'FCO2S2{O7!v\$!so/Q2zQ1]O2S2|!sc9+01FO2!s`6!#CH$!$2h71Q2a!#f]0O1S2}O2S2~!t4$jQ28!tk+HPO2S30!t1E!#i=11Q2!t+,3!s'$!$&o+2S33!w%,fQ1gO1!tC/D!tC$4!uNN1Q2bO1S35O1S36!uO-37O2S38Q1]!v]$X!$3|,O2S39!t2%1`!uO@2Q3!vK/3:O2S3;Q1j!u;'O5!slC2Q!uv1<!sd$J!s_G!vs+2c!tM%=!tZ,O2S3>Q1n!zZ$!ssH!s%$!#_P$!sk/?Q1!#I:$O5!sh1!{6,g@S3@!{6+3AQ2_O2S3BQ1j!#<j$!$&\/!#;e,!x/'HQ!{k5!{^4HQ!{S>G!{S4HQ!zt/!zg4HQ!z$9!ys4HQ!y;/!y-4HQ!x^?HQ!x>:HQ!wd+F!sA5!w:8HQ!vp?!#7L@L!#7L%J!#7L8J!#7LE!#w\D!vQ+J!x=GK!x=?J!x=4K!x=AK!x=KK!x=AK!x=@K!x=;K!x=,I!sA5!x=8K!x=B!u&-L!vI?K!vI4L!vIAL!vIKL!vIAL!vI@L!vI;L!vI,!sA6!vI8L!vI>!{^AP!{^&N!{^9N!{^FR!{^MN!wn?M!wn4O!wnAO!wnKO!wnAO!wn@O!wn;O!wn,M!sA5!wn8O!wn@!u$-P!upAP!upKP!upAP!up@P!up;P!up,N!sA5!up8P!up<!z^AT!z^&R!z^9R!z^FV!z^MR!w=AS!w=KS!w=AS!w=@S!w=;S!w=,Q!sA5!w=8S!w=>!t~-T!uOKT!uOAT!uO@T!uO;T!uO,R!sA5!uO8T!uO:!ydAX!yd&V!yd9V!ydFZ!ydMV!vtKW!vtAW!vt@W!vt;W!vt,U!sA5!vt8W!vt<!t|-X!t|AX!t|@X!t|;X!t|,V!sA5!t|8X!t|8!xpA\!xp&Z!xp9Z!xpF^!xpMZ!vIA[!vI@[!vI;[!vI,Y!sA5!vI8[!vI:!sa-\!t[@\!t[;\!t[,Z!sA5!t[8\!t[6!w|A`!w|&^!w|9^!w|Fb!w|D!tn+^!v$@_!v$;_!v$,]!sA5!v$8_!v$8!s_-`!t;;`!t;,^!sA5!t;8`!t;4!w;Ad!w;&b!w;9b!w;Ff!w;Mb!u`;c!u`,a!sA5!u`8c!u`6!s]-d!sx,b!sx2d!sx:d!sx2!vXAh!vX&f!vX9f!vXFj!vXMf!uE,d!uE2g!uE:g!uE4!s[-h!s[:h!s[0!uxAl!ux&j!ux9j!uxFn!uxMj!u$:k!u$0g00hL!#cgTl!#cg'k!#cg@j!tN$!t;$p+01IOG!vu0lQ3AQ1nQ2z!tq/lQ1o!s?$XO2S3CQ1ng00iYS3DQ1Cp,1t!t|+i241tn0112400030!s#$S3E!x-4m!t78mQ!t+$Q3E!x&B21!x&&o!x&9o!x&E23!x&Mo!t|720!t|-!u|$3DQ3Dg00k4S3Ff0O1!u1$!$N4-!#dk'GO1S3!s'$H!#bV+IQ2yf0!$@7$E!$C>&y!$7p%lMS3JQ2fQ1O!sJ%O2!t#-!$B#-!#b'$`O1S3K!#a>/!t3$L!t+,!y:'!sw&!s:$!s2$Q28!#<m+!$rK0Of2!tK'!$aT/!#wm$1O3S3MO2Q1NQ3M!$aW%S3N!w'-!$]q/!#j=&3O!t$'3!s~+!{x%2S3P!$qb$MCg00ljS3Qf3!tQ&!$MtIp+027!#yj&f4!|:'26!|:@25!|:,!$M{$!v$36!v$9+02!$gi$3!$w\%3R!$dY7!u}-+028O2!sz'3Q!${7,f7!}d'2<O5!$8]1p+02;p!$8`1f8!uX+:!uXA9!uX08!$2>$!t8$!#h#$!sv&9!sv+;!svA:!sv04!$+K,f:!sj+<!sjA;!sj01!#E~'2>!#if&2yf;!zn$!#ZC&f;!#by&!sS+?!#iQ+Q2yf<!$JK&!s[-<!#Zv,2>!#Zv$!~9'@!se-3@f=!t=%_O2!#9R-!sS'A!sP->!t7%n!tJ-!s9$!sV/B!t'1?!sY%X!s^%3DQ1Cf?!xP+!#6K2O5!yO%g00nDS3Sg00oHS3Tf@O2!sc&@!sc=3i253Csd!zA$5i264Cdyn!s4$6i273Cmc!s3$7i283CDL!s3$8i293CFC!s3$9i2:3HT!s@%:i2;3Ha!$ss$;i2<3Hs!sg%<i2=3HR!{R%=i2>3L!st&>i2?3R!s3&?i2@2HB!s2$@i2A3H!tO&Ai2B3L!tB&Bi2C3R!s3&Ci2D3HttpB212Df0Q3Fg010TS3U!#6o'3IQ2yQ3U!#6I2!s9$Q!#6E&!sG&O2Q!#5k7!sf+K!s3'!#5m>!ss+S3VQ!#5G73O!sM+3Q1EQ!#5-+Q3Q!tZ,!#5&M!$wM'Q3U!|m+5!|mA4!#5'43V!#4p5!$wR$3W!#4p%W!#7r'X!#4s>7O2S3Y!u^/!#4w+!ts%!#4x$;!#4x7:!#4x2!uN/9!uNA8!#4y:;!#4y-!sw/!#5rO!#4z-!sk/!#5gO!#4{,=!#3#+!xi&S3Z!#4J'!z+&!#5$/>Q1oQ3Z!#4s0!sO%!w{+=O2S3[!#4w-!#5^-3@!t9+\!#4{;@Q3\Q1nQ3Z!#592!s?$!#4T%2KO5g011oS3]Q1CQ2K!#Ao%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!~I%!~G%2IS3^!~G3^!~G5^!~G0^!~GA^!~G/^!~GC!ss&S3_!~G@^!~G:^!~G`^!~G__Q!}u8!}h&^!}h5^!}hU^!}hs^!}hg^!}hq!x2$S3`!}?-^!}h:`!}h3!zX$!}[@!t+&a!}[?a!}[$`!}[5a!}[,MO5Q!}V&M!}V~!}V03dS3b!}V3b!}V5b!}V0b!}VAb!}V/b!}VC!ss&S3c!}V@b!}V:b!}V`b!}V_c!}V@b!}V5b!}VUb!}Vsb!}Vgb!}Vq!x2$S3d!},-b!}V:d!}V3b!}VD!t+&e!}V?e!}V$d!}V5e!}V,N!}V,N!}V~!}V&!#J'%103010101p,3RFCp,3L!s+$Hmcp+01Op+01gp+01!s5$nftfpflfWfSf6f2f1O?i2E2t0!sz$!%6B&3SQ3Tp,1tO2S3fQ3EO3g015?S3g!sE$!%;o$!u~'3!#Y-$f0O5i2F1z!ts$Ff1Q3ff0O6!sO,2!#YW&fO5g015]Q3T!sj'g016iS3hp+01L!tI$6!~f$!t3-fQ1ng018;!tk-iO5!sM21oQ3f!$:J%j!sX%9?!sX-k!sX:!#^K$lQ1jg01:CS3m!$;B%!sU:HQ21O1S3nO2S3oQ1jQ3Q!sX,!sU7IO1S3pO2S3qQ1jQ!%D]&!#p%824!ug%Q!uY44Q!uN$Q!u@44Q!u5$Q!u0:4Q!tu=4Q!tb9!#`C@8!#`C$26!#`C726!#`CE:!#`CK26!v/;7!v/;7!v/A7!v/>7!v/<!sg-8!tG;8!tGA8!tG>8!tG8!wNA<!wN&:!wN9:!wNF>!wNM:!ul;;!ulA;!ul>;!ul:!se-<!t+A<!t+><!t+6!vpA@!vp&>!vp9>!vpFB!vpM>!uQA?!uQ>?!uQ8!sc-@!sc>@!sc4!v4AD!v4&B!v49B!v4FF!v4MB!u0>C!u04p,3Hsp!u,$KQ1d!%8S&3rQ1K!#B;$2WO2S3sO2p,3Htt!sQ&3IQ!$Td,3!s='1o!s=+!#FU'!sL'!#FV:!sF'!#FW$!sc&28O2S3uO2S3vO2S3wO2g01;b!sE&!sj,yO1S3x!ud,2S3y!to$!s7&Q1HQ27O1S3zO2S3{!sn$=9!sC'!#ZV$!$@-'oQ3JQ1]!su-!tw'O2O3g01>P!tP03LQ!$OS+!s7$@!tE,!$R2+!$QA+2!tN$?g!sl02KQ3f!sf&fQ2N!sL&A<!ud1LQ3iO2S3|Q1NQ3i!%4y,:!uo%}O2S3~!sb$BQS40!#>f+K!#F&$!%3:3!$U[-O1S41Q!#?1$dfyg01CbQ1]Q2VO2Q1NQ1L!#DQ$!tY%!s<-2W!#lA,000!sH&1]O2S42g01DJS43g01Df!sv%f1O3pB0000i2G2Ha!{,$GQ42Q43!t,'!sz/12GQ1|i2H6__sat1pB212Hi2I!s6%2!s6$IS44Q43p-0Q1Cg01EJS45g01EjS46O1g01FVS47Q!s3&G6S48Q1Cf1O2S49g01GTS4:Q1C!sE$H2S4;g01HVS4<!s;'IAS4=g01I`S4>Q4>g01J@S4?g01J`S4@Q!sQ&Q4=Q!sG$Q!sB$KDS4A!sB;hS4B!u#%LSS4C!zM$LO2S4Dg01M6S4Eg01M]S4F!sA$3O2S4GO4g01N@S4HO7S4Ig01N`S4J!t27f3O6S4KO7S4LQ2pQ4>O1Q4IO8g01OD!sX,?O2S4Mg01Off0f2Q3]Q2;g01PXS4NO2S4OQ1V!s9%Q8f0f2O2Q4NO3dg01Qd!u,%f1O3O4S4Pi2J4__ff!w_$Ji2K8__varmap!s8$Ki2L5__wi!#i4$Li2M4__x1!xv$Mi2N4__p!s4%NS4Q!xA%!{l$M!wu%R!y<%!s3%S!y>-M!s+$NS4Tf!zE%!#Kt$4!sO$U!#4z$4Vp,1Sp+01]O3i2O7__arith!tZ$Oi2P;liafast_de!t~%PQ!yq-Q45!yZ$Q!yb&Q49Q!yN&Q4;!wI7Q!y09Q4KQ!y-9Q!y%'RCS4W!tB$GQ!y2%41O2O3S4XQ!y/$RfS4Y!s>$!yP%!}%$ZQ10Q1rO1O3S4[O4Q!y=%\O7S4]!xr,!tI>Q!t-$Q!t%&ZQ1<O3S4^!sq&O8Q4MQ4P!xL%!x@%!x7%!x/%!x#%!w|+f1!wP%f0!u4$!wK&_O2S4`!s@&1!wh&aQ1^!~V0!x>&f0Q2S!w|-!wq%!wb%O:Q1EQ!%BP$4Ug01SIS4bQ3TO!t;$\Q1Kg01TOS4c!s;$p,1S!#4t$41!|y&dO2!sQ'!si%UUS4e!si0Q1oQ!s9&!#6E+!%P:'2S4f!s~&!ss%O2Q!#6}-!%SI$d!#6[%ep+01`!yjz!xD@!y;%dO2S4g!xO$G!xA&Q4KO7!y1JD!z9%V^S4h!zZ'gO3S4i!y6Y!v|$df0O2f!#>D&LQ1If1!tx&j!y$:3!%{Q&3Hsp!y&1S4k!}i~!}i=!v&$EQ!}'+O7S4l!vuJ!~F%i!vj$!sk$!|}_f0!%K\&4m!z|'j!vn$!|p=3r!vn0S4n!|u;1o!%NX%2S4oQ!|{2Q!|v&Q1e!x<&d!|u&p!|u/!|]+!s9,f!sY%!sN%!#DW%!#G,$@p+02OQ1xQ15Q1HQ2aO1S4q!%sd$4rO2g01WAS4sQ2zO1S4t!$/f%!sd63p!s\&uO2Q4s!#]J$1!sV=1HQ3HO1S4v!s^&w!s^$Q3iO1S4x!s_@11Q3G!#B7$y!sd&z!sd&kO1S4{!sdC20!sd%|!sd&}!sd&!#L_&1S4~!sjDH!sO$50!sj%51!sj%!#Iy'1S52!sj=2_!s]&3!tI&8O1S54!v~>n!sW&5!sW&;O1S56!w#AKO1S57!s_&8!to&~O1S59!t8>x!sW&:!x8L1cO1S5;!s^&<O2Q!yA%!sT7]!sL&=!t]%1eO1S5>O!%IF1O!#[6EQ!#Of%O!#Of8O!#OfES!#Of@p+02I!u=0QQ4r!uU+!v-1RQ!{bCRQ!{L%x!sA8!{%${!sA8!z^$!zP6RQ!z5$!z#7RQ!yq$!yi7RQ!y[$!yS7RQ!y=$!y57RQ!y#CRQ!xi9RQ!x[$!xS=!sm1S!vfDS!vf=S!vf=S!vf=S!vf=S!vf=S!vf=S!vf=S!vfDS!vf:S!vf?!|9AU!|9&S!|99S!|9FW!#XyD!tz-U!x3DV!x3=V!x3=V!x3=V!x3=V!x3=V!x3=V!x3=V!x3DV!x3:V!x3A!sk1W!vB=W!vB=W!vB=W!vB=W!vB=W!vB=W!vB=W!vBDW!vB:W!vB=!{MAY!{M&W!{M9W!{MF[!{MPY!wg=Z!wg=Z!wg=Z!wg=Z!wg=Z!wg=Z!wg=Z!wgDZ!wg:Z!wg?!si1[!u}=[!u}=[!u}=[!u}=[!u}=[!u}=[!u}D[!u}:[!u};!zdA]!zd&[!zd9[!zdF_!zdP]!wJ=^!wJ=^!wJ=^!wJ=^!wJ=^!wJ=^!wJD^!wJ:^!wJ=!sg1_!u`=_!u`=_!u`=_!u`=_!u`=_!u`D_!u`:_!u`9!z&Aa!z&&_!z&9_!z&Fc!z&Pa!w,=b!w,=b!w,=b!w,=b!w,=b!w,Db!w,:b!w,;!se1c!uC=c!uC=c!uC=c!uC=c!uCDc!uC:c!uC7!yHAe!yH&c!yH9c!yHFg!yHPe!vh=f!vh=f!vh=f!vh=f!vhDf!vh:f!vh9!sc1g!t~=g!t~=g!t~=g!t~Dg!t~:g!t~5!xfAi!xf&g!xf9g!xfFk!xfPi!vK=j!vK=j!vK=j!vKDj!vK:j!vK7!sa1k!ta=k!ta=k!taDk!ta:k!ta3!x+Am!x+&k!x+9k!x+Fo!x+Pm!v-=n!v-=n!v-Dn!v-:n!v-5!s_1o!tD=o!tDDo!tD:o!tD1!wJ@3!$rS%2!$rS82!$rSE33!wJO31!ui<32!uiC32!ui932!ui3!s]13!t#D3!t#:3!t#/!vhA5!vh%33!vh8!s=&!vhA7!vhP5!uLD6!uL:6!uL1!s[17!s[:7!s[,!v#A9!v#&7!v#97!v#F;!v#P9!u$::!u$,g01XF!$2N3pO1S5?!#iu+2S5@Q1KQ!&a|/qO1S5AO2S5BO2g01YZ!sn-!$0['m!si,CQ1N!s7+!$06,!$yC$!&hi+5DO1S5EO2S5FO2S5G!s^0!$43,5H!tG$[0!u74!${E'!$zP4!s%+y!$1L-!s$1S5IQ3kO2S5J!#r%%3k!$6i&I!$5L+!uS,!|k%!$|i311!${q2!&gy<S5KO2S5L!uI$\DS5Mg01\eS5Ng01]nS5O!#{n$3<g01_5S5Pp+03>g01`:!$%?$`WS5!${e$1SQ!s0$Q2z!s/&1e!s/&!u3+!s>&L!s/%!|9$!s:'J!sd'6!sR0!wI+!sa1!s/63k!s/'i!sSE!s\,8!s8,45Q1!}q$!s$IS5Rg01a7S5SO3S5Tg01b?S5Up!%w[&!|K$p,!&wn,BCO6g01cNS5VO4S5WO3S5Xg01dSQ2>g01e\g01fNS5Y!&p'7!s%mnO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5!t7$oO1S5!~?$!}w$rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yg01gWS5zQ1LO1O4S5{Q5QQ!zW$h`Q5YQ!sg%|Q1L!$R3$iiS5}!s?$!t2$~Q5zQ1s!}j$60O4S61Q45Q5NO1O3S62!$'l~!$'l?5?O2!$'i4S63!$#u&g01k2!t+VGg01kVS64Q4D!$$0&6!$'yU5?!$'y&S6!$|{%f1Q1LO3g01l=!#8V'!$$745B!}u+f4!$+#0!%tl&Cg01lZS66Q5WQ5yO2Q!s1&!xW&2O3O1eQ!#4#+!sC${O4eQ5MQ5NQ5XQ!x8,Q!$Yv$1e!s+$uQ47!&CQ$67Q67!#<:&?Q67O1S68g01m_S69!t%&>Q4!&4m$1nO4g01n`S6:Q67f0O2S6;!#:^%Cg01oBS6<!%4^$tO3O2i2Q2bs!vY$Q!#;O%Fg020?!u'+!&]c&Q1tp+02\!tw't!s+$!$Er$tf0O3!sc%!zK%!zHC!$,|E!$9D&1sO2O3S6=Q64Q6=!z$+!xy?!ti-of0!si$S6>Q6>O3!xV%f0p,1SO1!xF/g021J!uN$\Q1]Q3JQ2_g021jQ1n!#:C$S6?O2g022!sM$6?!ubI!}+QIQ4\!$5=-!}SWDQ4E!vI/!sS?6=g022mS6@!$2+,!$2-C!|q'MQ4_O!$ME'L!$;n$!w5%!&kf$Q6!&kg&!|u/!wE%p+0!$d{$!$1x,3!~F$!$1s%LO2S6Bg023T!$%R$6CO6Q1uQ!{{/68Q!{n+=Q4sQ1o!}?$Pp+03?Q5TQ!#:f1<!#:f3Q5VO4S6DQ5|O2!tE$!|Y&Q!|J,Q!|E&66Q6DQ60!~=$2!|G'!~E361O4eg02!~;$Q5XO2O6O6g024VS6E!~o0Q!sH${Q62O3O4S6FeQ6Fg025^!s?$!s}'=Q6DO3!sU&61!s^,!#8X'O3S6Gf0O4Q!t0+=!tz$GO4S6HeQ6Hg026mS6!$'M/3@Q4rO2S6J!#Fh%E!sD3uO2S6K!#J/-S6L!sN6wO2S6MQ4xO3S6N!sG6zO2S6OQ4{O3S6P!sG6}O2S6QQ4~O3S6R!sG551O2S6SQ5!~p$T!sG63O2S6UQ54O3S6V!sG65O2S6WQ56O3S6X!sG68O2S6YQ59O3S6Z!sG6:O2S6[!v,1\!sN6<O2S6]!vs$S6^!sG6=O2S6_Q5>O3S6`Q4!u2$aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2f^Q6IQ6LQ6jfZ!s1$NQ6ifV!s1$PQ6hfR!s1$RQ6gfN!s1$TQ6ffJ!s1$VQ6efF!s1$XQ6dfB!s1$ZQ6cf>!s1$\Q6bf:!s1$^Q6af6!s1$`Q43f5Q1|O4!s$9!ud,6JQ4s!}G,@!}G6=!}G;kQ5YQ5rO1S6lO2O1S6m!z_/!zR$!}G$!sO%vO1S6n!sO%o!sO0M!sO0!#Dr45xO1S6pO1S6qO1S6!tA$sO1S6tO1S6uO1S6vO2!#Rj06O!s|0!sQ%w!sL4Q!sL1!t3$x!sL4S!sL-y!sD4U!u6?!tm%yO1S6zO1S6{O1S6|O1S6}O1S6~!st4W!st-}Q!#E5$3!$Z=$70!sT4Y!sT62}!sT%1!sT4[Q!wA2]Q!w{2_!sv-|!sf&4!$+-5!s$%S72eQ72eg027HQ6k!yZ&Qg028QS73Q1Cg0291S74O2S75g02::S76Q1CQ74Q4qQ6lO4Q5QQ75Q!s=+3pQ6n!s=54vQ6v!s=6yQ6w!s=6|Q6x!s=550Q5y!s=52_Q6~!tX6nQ70!sk67Q71!sT6x!u-85;!u\81]Q5|O4Q45Q75!#Os<S77O3S78eQ78Q6IQ1EQ2SQ1N!$_u7!s%~!s%IT!#UW:!s$iS79O1S7:O2S7;!#@h%!#@k&2zO2S7<Q1NQ2zQ!sJ%=O2S7>!sM01eO2S7?Q1NQ1e!sM&@O2S7A!sM0!#Z#,7BQ1N!#VY,EO2S7CO2S7D!t$1LO2S7E!$co&!wa$5D!u,%FO2S7GO2S7H!sZ&!%/R,!sD%IO2S7J!sx1JO2S7K!sx$J!sM&!t3$M!up1!#]`+7N!uv$!#]`'XO2S7OO2S7PQ1EQ5GQ1EQ!tR+!t{279!t{%QO2S7RO2S7S!sL$S!v81kO2S7T!v2$k!v_&UO2S7V!uP'!$h+&!sB%WO2S7X!t@9!s%&1Q11Q35!tL%Y!x[,ZO2S7[O2S7\!sf3!t&%]O2S7^!uJ:!ur$_O2S7`!u718O2S7a!ts$8!so&bO2S7c!si4!uN$dO2S7e!#>?$7fO2S7gO2S7hO2S7iO2S7jO2S7!v4$lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2Q6IQ2SQ7;!#K|%4QQ4Tf0Q!$bI'2QO3S7x!#RI/!#VXa!$`XJGQ6@!#OU%!vL%y!$aH&7z!#UMO4`Q1Nf1!sl&{!#U17!$`4'!ug%|!#KF/4Q6IQ7>Q7w!s/$<Q7=!u{+!#VY&CQ5QQ46g02:ZS7}g02;FS7~!#:%$;oS8!sM%hO2S81Q!s?$Q!s:&!%|c$O2S82!s9'gO2S83O3S84O3g02<XS85O2!w5'O3!w7'g02=DS86!u^$8Q1Cf2O2S87f!s@$bS88!v~$O4!#[7|3IO2S89Q4EQ!$lZ%!'SQ%2S8:!#P}'!$lR84O6S8;!#R9-!#RwS!t#95O6S8<!$aQO!#Vb+8:O3S8!#S1&O8!z+Ci2R4__x!#O_$!'MA$Ni2S4__p!s:%S!y?0!~q%3If1O2!'W2$EQ4Sf4O!$az'of2f3O2S8>O2!#\~9R!zy%!s+$S!}h$Q3w!$zb'p,1Sfk!{5%6!}s8!t`1!z|&Q7}!zY1iO2S8?Q!{-'>@S8@!s1&iS8AQ1CQ2fO2S8BQ81O3Q84O3O3Q!zj9Q!ze%!zk/!u[$Cf2Q!zf+f1Q!zrc8<!{4Y!xm$8:g02?RS8DQ!{H+!uY%!{E+7O2S8FO3S8G!$cx%!{n%LO2S8H!{X+!$i^\!$}O&S8IQ4EQ8F!|TB6O6S8JO7O7!|X]!t$97O6S8K!#\l1!u8?8=Q6@Q!#7Q'!|JE!|B%i2T4__x!#ae$T!#7d%!|H$i2U4__p!s@%U!zw61Ef3!#<T&of!%'D%f!#sD$!%'=4f2O2f4!#sc&Ef6Q1KQ4a!$hC%Q1NQ8>Q7:!},BT!}3/!s+$Uf0Q2SQ3uQ3t!%+;,!}E68!#9Q5AQ7v!s/$?Q7@Q!$lrd!$l%Ji!ws2!#<CNmQ1NQ4j!vK1!#<A'Q!$kK1!u^%DQ7u!s/$BQ7C!#n`~!#n`?3x!#n`6!%#J/!#mkS3x!$rf'!$}n6f0Q3{!#IC'fj!#mS1!$rQ~!$rQB!v1%zO2!#ff'!#B~T5E!se+S8L!$rVY!tR$2!#C1$5EO2S8M!vg9y!vg<!y}&HQ7t!s/$EQ7Gg02@5!t8$Kg02@c!s1+AXO3Q1LO4S8NQ3]g02B=g02BcO2S8OO4S8P!sk$JQ7sQ6IQ3PQ7I!#GN1!%V6+!#Lz&!s6$!%Me$!xS:!#4l0!#<h2g02CI!s-%D2!s-&SQ17O1O!#DL'jO2O3!#=?&!#=4%Q!#E++@!s+$!#=3$_O2S8QQ82O3!s?'QQ8!#U?,!#=BF8Cf4!#=80!s=%!s8%f2!#=c%4O2O4!#=LE!#96?FQ64!#<y&!#<q$Z!#<f&pO2S8RO3Q8IO3!}q'!#;5Y!tR@!#FJ-1!#<z'S!#=p_!uH%SQ!#>r&!#>g+!#=P$!u?Z8K!}\G8R!~;^7FO2S8T!#=h,!#=jH!#=b$i2V4__x4!s4$V!#=p-!{q61VQ1Cf2!%?u'!'y2$!%?n+!#Ga+2!#=o+of2!#>3%3!#>3'f!%J-&f7Q1Nf!s6+Nf3!uF$!#=t1!#=z<V!#>$-f0Q3PQ3v!%BB,!#>$42MCfifk!~a&9!#4M5MQ7r!s/$KQ7L!#;L~!#;L9!#E+$!%/i[Q!%/d'8IO3S8U!#>}V!#Bs0!%/i6!#G'+VO!%'~81Kp,1KQ28O2p,1Kp,2HK!#<G~!#<GV28!#<GS8U!}i$T!vuY!%/l'8!#FO'V!{Y1!va1!w/'p,1K!vf<!zw&PQ7q!s/$NQ7O!vzb!$2-+!#BOR65!#BA:!$0n-7!xx~!xxX5A!#BA_1X!se,!y$Y!tO$!#B>%1X!y#:5@!va<!xs%5GQ7p!s/$CQ5F!#@c2!vxmLQ!#[^0!y:K!#9Q2EQ4R!%I&$!yJ6!#7}'5HQ5F!$B''f6O4!yS8!u\t!ym<8LO7!ux1!#G~K!ux5!xr%!xM$EO2!#\c%!#H+6!v-0C!v-<!#H5+oQ!#GK%SQ7n!#HA&RQ8NQ!#Gh$W!sC'mQ!s2&VQ7l!s/$TQ7U!#Oi~!#Oi?5I!#Oit5I!#OiB5LQ3kf5!#J6F!#_u2!#IS1B!#IH%!#I9L!s+%7f3!#I?,3!#IK=3!#Ix2!s_:!#IhG!#`6<!#GZD4G!#J#%8!#?`'!#Hh$8O2S8X!s4'yO2S8Y!#LB%!#6s+K!#6s7!tuQJ!#=FAYQ6@Q8X!t657z!#GRP!}w:!s%%Ef!%[i$of0!$RU'f1!#^#$O2!u`%2Q1Ef5Q1Nf3!#^@%1Nf2!#]fQf0Q5GQ5J!$U54!z|$f6O7!~k6XQ7kQ6IQ3|Q7W!#S+13~Q3iff!#=$~!#=$M6@!%U6,0!%az$3!x'9!#<VSNf0Q3}!w@$!#so93|!v&6!vb&\Q7j!#6C&[!#6C&!s7$^Q7i!s@']!s@0HQ7h!#7'&`Q7g!sL'_!sL0cQ7f!s/$aQ7b!w@cL!#JKO!$HG037O2O3S8Z!#@ZV!%^=&!#fg%7O2S8[!#b\7!#zP~!#zP;8Z!#d}]`Q1NQ8[!#d}:!#z07eQ43!x^'d!x^+!$</<!s$3!$$--g02E1S8\!$<A%A!$<A5>!$<A98]Q5qO2S8^!#K7%^!u<$O!$/O08\Q8]Q5rO2S8_!sO&_!sO>sO2S8`!sO&`!sO>tO2S8a!sO&a!#@q%!sO7uO2S8b!sO&bQ7F!sO;vO2S8c!sO&c!sO>wO2S8d!sO&d!sO>xO2S8e!sO&!&1x$!sO86pO2S8f!sO&f!uC=6!w7$g!sO&g!tI=6!w7$h!sO&hQ7Q!sO;!w7$i!sO&i!sO>!w7$j!sO&j!w`=6!w7$k!sO&k!sO>yO2S8l!sO&lQ7Z!sO;zO2S8m!sO&m!sx>{O2S8n!sO&n!v=>|O2S8o!sO&o!w`>}O2S8p!sO&p!tI=1fQ6}O1S8!wh$r!sW&r!&R^%!$?|=!s$3S8seQ8seg02F6!y\$QQ73g02G@S8tQ1CO2S8uQ76Q!s4$Q5qQ7:O4S8vQ5QQ!s@0r!s@&w!s@4s!s@&x!s@4tQ5EO4S8y!s@4uQ7FO4S8z!s@4v!s@&{!s@4w!s@&|!s@4xQ1XO4S8}!s@36p!tP&~!s@4q!st%90!s@4rQ7QO4S91!s@4s!s@&2!s@4t!uz%93!s@4u!s@&4!s@4yQ7ZO4S95!s@4z!sZ&6!s@4{!u+&7!s@4|!uz%98!s@4}!st&9!s@38qQ1UO4S9:Q45Q8uO1S9;O3!s$IS9<O2S9=eQ9=Q6IQ!#_w+L!#8C2@!#8C1Q1gf0O8S9!+Hs$Q9>!&Zx&9?pB!'[0$E!swQ!$4n$!s|%@!s|&@!s|+A!s|%S9B!t#Th!sz%!+SO%9!#_t%2S9D!sz'E!szTi!sz%!+F;$Q9FQ1HQ1SO1S9G!t&%H!t&'I!t&Tj!t&%J!t&&J!uz+K!sz'L!szTk!sz%!&pb%9M!#58%!sw'N!swTl!sw%O!sw&O!ts+P!sz'Q!$?[$9RO2S9SO2S9TO2S9UO2S9VO!#u'%G_S9W!t5$f0O2Q9?epB0123Q6IQ9BQ9VQ1CQ9W!tR$!sH%A!sH/EQ9U!so%I8!tq$!sJ%D!sJ/IQ9T!sJ%J@!u8$!sJ%H!sJ/LQ9S!t8&,2B!tZ&K!sH/NQ9R!sl%KY!v9@f0O7!s^-Q!$fD%9Wg02M!#_:&!t-$P!t-'!#C12!wS2g02NJS9X!#Br%C!#Br5@!#Br99Y!}_%3S9Z!wp&Z!&sK+!}\69XQ9Y!}B-3S9[!s_&[!s_Gh!sZ%\!sZ&\!|z&!sZ@i!sZ%]!sZ&]Q!|R%!sZ@j!sZ%!#EA%9^!tjGk!sZ%!#EL%9_!{j0!sZ:l!sZ%!#EW%9`!t61!#=\2S9aeQ9aeg02OP!wu&B!wu6?!wu9!#8'21gQ1U!s=6!'AU%!sB8hQ28!s=6iQ9G!s=6j!sk9kQ1X!s=6l!sT%!#9W32S9beQ9bQ6Ig02PZ!$gH%AQ9YQ76g02QcS9cQ2;g02RjQ!$z+$2_O3S9dQ2>O4S9eO4S9fQ43!$tZ0!&Z0$!%vp&!&S-$^O2S9gO!$sW%Q6IQ7?Q9g!$5F~!$5F1!%zI'!#r:$_O2!%zQ^!%z@-!uX+!#Ob5!$5a4BQ!$ns$!zr'!$n\$9YQ5|O2S9h!$n,$!+HI&9h!t,,O2eg02T1S9iQ9YQ9dO2eQ2;p-0g02U7Q!wt$Q9eO3g02UT!x?-g02VY!sF-S9jO4Q!sm&jO2n01!&xs$20101eQ9feQ1|O4g02W6!y//5QQ73!so%O2S9kQ9eQ45Q9kO1O3S9lO4S9meQ9mg02X@p,2fxQ1ag02YMS9nQ5[Q5QQ2;Q2>Q45Q2;!s]%oQ5QQ1?Q74O1Q6:Q74Q60!#dE$!s<&!sN%pQ77Q9<Q9lp+03DQ5RQ5S!}]3A!}]7Q1{!%8;%BQ1~g02ZfQ5zQ23O1S9q!uM$4Q5Y!}Y%!s4,!$N\%!s9+|!sB-i!sP0j!s40k!s40l!s40m!s4+6~!s=,5Z!sK,!$e'&!%4n-!$WJ,9rO1O2!sS'zQ28!t-/5]!s40^!s40_!s40`!s40a!s40b!tt,l!s/'n!s/&70!s8'x!s8'!sS=5y!s8'v!s/'w!t6-m!tD0n!s40o!s40pO1Q45!x|%3!s$aS9sQ45g02\0S9tO1Q1fQ8q!t<%8uQ!#NC'!#N2'!#My'!#Mh'!#MW'!#MF'!#M5'!#L|'!#Lk'!#LZ'!#LI'!#L8'!#L#'!#Kn'!#K]'!#KL'!#K;'!#K&'!#Jq'9:!s/&!#9u-7Q!#9u<!sB8h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=85Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9!xm95!xQ95!xQ95!xQ95!xQ95!xQ95!xQ95!xQ:o!s=9p!s=%!#R}L!s$cQ5QQ9cQ9dQ45Q9c!#w;$5!#;<%9cO2!#45$9c!#4K%3!s%'4!#Zt$9uQ8tO2S9vQ74O2S9wQ76Q!s4$!s/$uQ8tQ76!sV%!#B4$O4!%,2%0O4!t&$wO1O3O9S9xQ6GQ3]!#\%$]7S9yQ47!%'d$2S9z!sw$!s9+Q!sU$O4S9{O2Q1VQ9zg02^AQ1aQ!#<j$4NQ9oQ9pg02_CQ1{!#<=$g02`P!t[$RO2Q9lO5Q!%+q&8Q9{O3dQ4Og02a0S9|Q16!%8;$6!%8m$!$wl$6f2O1f1f0!%8g+2aNS9}!#tz$Q!s/$1O2O3S9~!#A\$!sN%Q9}!,,b$!s/%0!$>#$!sx$3O1!sA$!%Ms%S:0Q9~!sB&4O1!t$$!sB&g02b8f2!tO%f0n20!#@^&12!s-%0i2W2b!#ET$Wi2X2b!&N$$Xi2Y1n!s1$YS:1Q!uW4:!#CU$W!s+$X!s+$YS:2f0Q1<Q1}Q4sQ1{O1S:3!&r+%1!wC&!uR$!sK%!uT$Q1<Q:3O2O3dO4i2Z1HpB212Zf4!,?a$f0OL!%Qe-g02b\S:4!#KW%E!#KW5B!#PN9:5g02cbQ9xO1S:6!w\%EQ2:Q1VQ2;Q!,2E$2dgg02f0Q77g02g9O2Q:6O2O2Q2>O3S:7!$}6%!%RJ'G!%RJ4!tv%h=S:8!#DT%CQ:5Q9xO4!%Su4E!#B`%C!%Su2!$~=$!u+$iB!u+&9O2O1g02jES::Q:5!s_$g02kM!sG&;O!%WO&!#O+$!x2$2O!%XJ0!v]+F!v]6C!v];<Q!vS0!v$5H!v$8Q!u{+DQ:<!u{:F!u{&D!u{:<Q!uq%Q::Q:<!ss&!ub9!%X'@!+<D%3!+<D83!+<DE3!+<DD!w+2H!w+6E!w+;=!w+CJ!w+BFQ:=!w+:H!us&F!w+:=!w+/=!ss&!w+3!uQ0I!uQ6F!uQ;>Q:6f1!uQ6@!#5]$!uW&K!uWBGQ:>!uW:I!uW&G!uW11!uW'>!uW/>!ss&!uW1!yUAK!t/&I!yU9I!yUFM!yUD!v|+K!v|6H!#Ye9:6f3!vy86!vy-N!vyBJ!tG&L!tG6I!xE;?!wS:!+5q%3!+5q14!wS'?!wS/?!sP%!wS4!uE47!uE-O!uEBK!uE&M!uE6J!uE;@!uE:M!uE&K!uE15!uE'@!uE/!{/%!uE1!ypAO!t,&M!yp9M!ypFQf1O2S:A!ys@!vm29!vm$!sZ3!vd0N!vd&P!vd6M!vd;B!vd:!+3>%3!+3>18!vd'B!vd/B!sP%!vd2!ti-O!ti&Q!ti6N!ti;C!ti:!&NY%3!&NY19!ti'C!ti/!t1$O!ti/!xMAS!t'&Q!xM9Q!xMFU!#3?D!v6'Q!v6&S!v66P!#3G9!v39!+0V%3!+0V1<!v3&!t5%T!t56Q!wE;D!ve/D!t&%!ve0!tQ3!&I~%3!&Ig$S:E!tT+=Q4s!#]C$:F!sH,O3S:Gf0!#nN&!su$!s[3!u1+U!u16R!u1;HQ9q!u1+H!t@%45Q9t!%B{$!u6:V!u6&T!va1>Q!u'%!s=%!xF'ef0O1Q:GQ:1Q!#Gv&24Q:F!':t&3!#Gn124!#Gn+F!#Gn%!#Gi$!yV&!,TI$23Q1|g02lQ!s4%O2dO3Q:FO!#hs$=Q:F!sS$!u33!+/`%3!+/I$S:I!u6+@f0!s?,O3i2[1b!w:$[f1Q24!'9m$!su3W!su&U!v&1?!{m&!s=%O3g02m4!|\>!&GZ%3!&GZ83!&GZE3!&GZ?f@Q6I!yQ'!ui-!t-&!+2N/5f!$Uv+Q28O3S:J!tA1E!tA&!+2a5S:K!}p$6IQ:JQ:K!tE$!%Qw+f!%V2%:L!%R=$:M!sD3uO2S:N!%S'/:O!sK3wO2S:P!%V/$:Q!sD3zO2S:R!%V+$:S!sD3}O2S:T!%V%$:U!sD251O2S:V!%U~$:W!sD33O2S:X!%U{$:Y!sD35O2S:Z!%Ux$:[!sD38O2S:\!%Uu$:]!sD3:O2S:^!um1_!sK3<O2S:`!vX&a!sD3=O2S:b!%Ul$:c!sA/!&h%+0O1!&a0$:dO2S:eQ4s!&y=&9rO2O1S:fO3S:gO2S:hO2S:iO2S:jO2S:kO2S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:r!~&&!tF4`!tF+sO2S:tQ4sQ28O1S:uO3S:v!yF$MQ:r!}s&!yv%X!&`v$1=!s{%f0!uq$!}J%S:wfvQ:Lf8Q4r!&}g$Q2<Q4rQ5QQ2:Q:d!s/'sQ45Q2!$Ix$3S:x!#Il$O6!tB$OQ:q!tB3u!tB2!wZ,!tI'yfrQ:Nf8Q4u!tI-uQ!t'2QQ:p!t'3w!t'2x!s|'fnQ:Pf8Q4w!sy-w!sy3SQ:o!sy3z!sy2{!sy+jQ:Rf8Q4z!sy-z!sy3UQ:n!sy3}!sy2~!sy+fQ:Tf8Q4}!sy-}!sy3WQ:m!sy251!sy152!sy+bQ:Vf8Q51!sy,51!sy3YQ:l!sy33!sy24!sy+^Q:Xf8Q53!sy-3!sy3[Q:k!sy35!sy26!sy+ZQ:Zf8Q55!sy-5!sy3]Q:j!sy38!sy29!sy+VQ:\f8Q58!sy-8!sy3_Q:i!sy3:O2Q:yfRQ:^f8Q5:!sf-:!sf3aQ:h!sf3<O2Q:wfNQ:`f8Q5<!sf-<!sf3cQ:g!sf3=!uI2>!uI+MQ:bf8Q5=!sy-=!sy-g02mNS:zQ1=Q!#4,$!#@H'X!#@H5U!#@H:{g02mlS:|Q9sQ:!'#}$1Q:ff<Q:dO!y`$1=Q:fO2S:}O6!u:,:f!u0/:f!u0'Q:}!#4i%:f!s=$eQ2@fA!t&$f0O6i2\1ApB212\O!$N%:!uM&t!#H/&{Q!tn&s!tn'uf<Q:s!tn,uO2S:~O6Q:v!tn'u!tn0u!tn,~!tn'u!s=$!tn's!tn%!ti'Q:Je!#=D$f:f1g02o1f1Q:xQ2=Q4Of0O5O2i2]2Hr!s~$]!s+$!$`r%i2^3Hms!sq$^!#BR$i2_4__rc!s4$_!sS$^i2`4Hinv!s4$`f1f0O2n211100001012!#ek%!sF$Zi2a3Hf!t<%a!sSEb2H!$^h$b!sRC!s+$2!sL'0!sL-123000i2c1e!u-$ci2d4Hsok!s4$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!uy%gi2h4Hsc!'Wn$!'5Y$<i2i4Hex!'5R$ii2j5Hbas!t6%ji2k3Hml!s3$ki2l2P!#B^$li2m3P1!'ZE$m!u%+0!u{;n3P1!'Zl$n!uV7!sS1o3P2!t5%o!v}Ep3P2!s3%p!sSEq2P!u%%q!sREr3P!']/%r!u%Es3P2!#k_$s!sSEt3P!']}%t!sSEu3P!'^X%u!sSEv3P2!%-3$v!sSEw3P2!}B%w!sS=i2x4RODF!xp$xi2y4RODS!s4$yi2z4Hst!yP%zi2{4Hsda!s4${i2|3Hdo!s3$|i2}3Ht!yi%}i2~2H!s2%~i304Htt'pB2130i314Hsp!s4%1i323CmlpB0132i336Celems!s6$3!z0D345C!{,%0134!v'D353Cex!sS$5!sSE63Cst!sS$6!vX>371!v'$3!$hH$5!s+$!~C%!'cw%!t8?!s^%0127i385Csta!t@%8!uqE94Cop!sT%9!uCE:3Chm!sS$:!sSE;3Ch!wY%;!sSE<3CBC!sS$<!sSE=3CDP!sS$=!sS'!}R<3>3CH!sS%>!sSC!s+$8!tNC!s+$!vK>i3?1C!w[$?i3@3_H!~K$3@i3A2M!tX%A!uZEB2MS!sR$B!sREC3_H!s3$3C!sSED2_H!sR$D!u_H:!sLH;!sLH<!wG?!{''3Di3E2HD!s2$E!uFEF4HPB'!sT$F!sTEG3HS!sS%G!x0?H3HL!#3b$Hi3I2MF!sY$Ii3J3HAG!s3$J!sf+!|k<K3HR!{;%K!sSC!s+$@!v>+!sL4i3L2C!xR%Li3M3RSL!s3$M!uiEN3RO!sS%N!sSEO3L!}>&O!sSEP3R!sS&P!xH?!uV+>!y<H?!srCi3Q2H!tF%Q!sxB=i3R2H!ww%Ri3S2!v$&Si3T2D!s2%Ti3U1!#5+$Ui3V2m!}f%Vi3W4reg!#9<$Wo").
Qed.

Goal True. idtac "h2_entry OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma o3_blk : forall regs m1 m DL OL bits h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  O3REGS regs bits h ->
  let n := arr_get BC bits in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6c4)) : word) m s6p_rom)
           (mkst R (if n =? 0 then ((waddr! (AddrP.f_build_tree + 0x6bc)) : word) else ((waddr! (AddrP.f_build_tree + 0x6e8)) : word)) m s6p_rom)
    /\ (if n =? 0 then O3REGS R bits h else I3REGS R bits n h)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb Hmc Hsp LFC RFC.
  intros regs m1 m DL OL bits h HG Hbits Hh HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL C0. open_ciT HC.
  destruct HR0 as ((P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P22 & P19 & P18 & P2 & P10) & P11). facts.
  assert (Vb : pb BC bits = arr_get BC bits) by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  cbv zeta. destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - run 10%nat [false] NoReads O3P
        [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold O3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
  - run 10%nat [true] NoReads O3P
        [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold I3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "o3 OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma l3_blk : forall regs m bits h,
  1 <= bits <= ML -> 0 <= h <= 573 -> O3REGS regs bits h ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6bc)) : word) m s6p_rom)
           (mkst R (if bits - 1 =? 0 then ((waddr! (AddrP.f_build_tree + 0x728)) : word) else ((waddr! (AddrP.f_build_tree + 0x6c4)) : word)) m s6p_rom)
    /\ O3REGS R (bits - 1) h
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_8p ()) [] "#+itp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%5=S1@Q1@g0089S1Ag00<7S1Bg00;<S1C!t>$f1O2S1DQ1Bf1g00L2S1Ep,1tO1O2O2Q1AQ!sW$<SS1F!sR%G!sR$Q1CQ11!u+$1!s%-!tR&!u>%H!s,%IO2O2g00JOS1Jf5f3f2O3Q1Ag030=S1Kf6f4!sG$@4S1L!uO%PjS1Mf6g00HDS1NQ15!t?'!vg$OO1S1Pg00HgS1QO3S1RO2g01WAS1Sf3O1O3g00EdS1TQ1>!s%$Ag00F>S1Ug00CAS1Vg00GBS1Wp,2fxf8Q1NQ1<!t4$2!uM-2!s%C!t^$XO1S1YO1S1Z!uw/[!s,%\!s:,O1S1]Q!u%%^f7g00ICS1_O5Q!tW'0g00MQS1`!v#$31]S1ag00;ZS1bf6Q!w}&O2S1cQ1FO2!u-4!wX2[!tK/!tO%d!tO&e!uj7!s+%!u%2f!sX&gn010!s#$20000f7Q1_O5!x<$Q1Jf0Q1cf!s5$6Q15O1S1hQ1LQ1`g00N1S1i!uT$O9S1j!x_$PJS1kO3S1l!sM$=Q1Mf2!y|%mQ1Mf:f1O2O3!{8%i201rpB1120O2O2i211RpB0121O2f0Q1Kf8f6!zq&!ss'9Q!yR0!yM$nO1S1o!uG&pO2Q1Sg00EGS1qp,!s2$emS1r!{k'S1sO1S1t!u[&!t$7!w>/!}y&uO1S1v!s2%w!t:&x!t:$p,2MCO1!suA1Q!sh%yO1S1zO1S1{!sk&|!u#&18;g00oHS1}!tx$2S1~O1S20!t#>1Q1y!ta$21!st%22!st'9?Q!so+23O1S24!soAX!so%5!so&6!so':CS27!vZ&1S28!slA!v@%29!sl&:!sl$f7!v=@8O1S2;!sX&<!sX$Q!x%%!wS1!{8/nO1S2=O1S2>O1S2?!{B-2@O2S2AO1S2B!tD>YO1S2C!tD&D!tD:!#5f-!s/%YO!}42O1S2EO2O1S2F!xrAOO1S2GO1S2H!tE&I!ucC!tB%n!t@5J!t@%K!wTA1Q17O1S2LO1S2MO1S2N!tH&O!zyL!sc%PO1S2Q!sc&RO2Q!|NC!|E%2S!sY&T!u`&bp,2sp!ua02P!uM,UO2S2VO1S2WO3!t&9XO1S2X!s}&Y!w~=!s%$2>!s~%!#7k'S2[!vX%\O3O2!s$7!tD,:Q1R!z~0!#9q+Q1UQ1V!#81'<Q1^f;Q!#8E0Q1`!so$aQ1bf:!tk$!#86$2]!#86%eQ!#6~3;!#6~22]f9O3Q1hQ!#6R+mQ1Mf>!#6I-!#6D+!#6?&!s>%f0!uE,;Q!#5s$!x#3<Q!#4w?<Q1|O2Q!#463<Q22O2Q!#3]3<Q26O2Q!#3/3<Q!~l':!t26!~V$!}f4<Q!}P$!|g4<Q!|I$!{e4<Q!{?@<Q!zy9<Q!z^$!z21<Q!yt$!y??!si-=!vcA=!vc:=!vc:=!vc:=!vc+;!t26!vc9=!vc:=!vc:=!vcA=!vc:=!vc7=!vcA!sO,>!|z+;!|zB@Q1^f?!|z?>!|z/^!|z=?!|z4^f=O!|z7Bf!sr$_!|}O?!y$A@!y$$S2`!y'$S2a!sD222O2S2b!y1$S2c!sD36O2S2d!y7$S2e!sD3:O2S2fQ1Sf>!tG62<O2S2g!y@$S2h!sD3DO2S2i!yF$S2j!sD3IO2S2k!yL$S2l!sD3OO2S2m!uk/S2n!sK3RO2S2o!yX$S2p!sD3TO2S2q!y^$S2r!sA0YO2S2s!yd$S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!}\8A!}=:A!}=:A!}=:A!w%&{Q1Sf?!w%4A!}@:A!}@:A!}@:A!}@AA!}@:A!}@7A!}@?!sM,B!}>+?!}>BDQ1^fC!}>?B!}>/|!}>=C!}>4|fA!}>8F!#;:RC!x_:D!x_:D!x_:D!#6v'B!wM4D!x\:D!x\:D!x\:D!x\AD!x\:D!x\7D!x\A!se-E!v$:E!v$:E!v$+!tq5E!v$:E!v$:E!v$:E!v$AE!v$:E!v$7E!v$=!sK,F!{\+C!{\BHQ1^fG!{\?F!{\/}!{\=G!{\4}fEO!{\7J!{\SG!xB:H!xB:H!xB+F!w34H!xB:H!xB:H!xB:H!xBAH!xB:H!xB7H!xB?!sc-I!uf:I!uf+G!tW4I!uf:I!uf:I!uf:I!ufAI!uf:I!uf7I!uf;!sI,J!{$+G!{$BLQ1^fK!{$?J!{$/~!{$=K!{$4~fIO!{$7N!{$SK!x$:L!x$+J!vq4L!x$:L!x$:L!x$:L!x$AL!x$:L!x$7L!x$=!sa-M!uL+K!t=4M!uL:M!uL:M!uL:M!uLAM!uL:M!uL7M!uL9!sG,N!zL+K!zLBPQ1^fO!zL?N!zL-30!zL=O!zL330fMO!zL7R!zLSO!wf+M!vW4P!wf:P!wf:P!wf:P!wfAP!wf:P!wf7P!wf;!s_-Q!u-:Q!u-:Q!u-:Q!u-AQ!u-:Q!u-7Q!u-7!sE,R!yl+O!ylBTQ1^fS!yl?R!yl/1!yl=S!yl41fQ!yl8V!ylSS!wH:T!wH:T!wH:T!wHAT!wH:T!wH7T!wH9!s]-U!tl:U!tl:U!tlAU!tl:U!tl7U!tl5!sC,V!y4+S!y4BXQ1^fW!y4?V!y4/2!y4=W!y442fU!y48Z!y4SW!w-:X!w-:X!w-AX!w-:X!w-7X!w-7!s[-Y!tR:Y!tRAY!tR:Y!tR7Y!tR3!sA,Z!xX+W!xXB\Q1^f[!xX?Z!xX/3!xX=[!xX43fY!xX8^!xXS[!vl:\!vlA\!vl:\!vl7\!vl5!sY-]!t8A]!t8:]!t87]!t81!s?,^!w|+[!w|B`Q1^f_!w|?^!w|/4!w|=_!w|44f]!w|8b!w|S_!vRA`!vR:`!vR7`!vR3!sW-a!so:a!so7a!so/!s=,b!wA+_!wABdQ1^fc!wA?b!wA/5!wA=c!wA45fa!wA8f!wASc!v1:d!v17d!v11!sU-e!sU7e!sU,!s;,f!v^+c!v^BhQ1^fg!v^?f!v^/6!v^=g!v^46fe!v^8j!v^Sg!uo7h!uo7i!uo+fO1O3g01XF!#~I$!te$!#`o$!#vj$!#x>$37O1Q!$36+S38!sL$!s7&!sU&37O1S39O1S3:O2O2g01YZ!s}-!t$%FQ!$#]'2S3;g00=1S3<!s<+!#x<2!#y=,3=O1S3>O2S3?O2S3@Q!s^-g00ljS3A!t&,B!tQ$[0!uP4!#~?'2!#yN0!s8-2MO1!s$;S3CQ23O2S3D!sx$qQ23g00lMS3E!t-$!u~$FQ1bQ!t]'!uj-!~h%!$#p7!$#v-!s+$!tTAGO2S3HO2p,3HLbg00Wcp,1Fp,1Sp,1pp,3PBLO4!wB/p,1SO2S3I!u/%!$/m%XfO2S3Jg00AaS3KQ2S!xo,39!t;%LO1S3MO2S3NO2O2S3O!s~/g00YoS3Pp,1pO1O2!v6&!s7'!tY&2S3QQ!sf%!$7M$[=Q1BQ3JQ!s`13Q!tv%!sM+WS3Rp,1F!#~O-Z!sT$2;!|Y%!sF5!xM72=!v\,S!vi+2Q2S!slA1Q!sU03FO3!sR'!uY2!#H,,S3T!#3X=pQ1^fo!#3X>n!#3X-U!#3X<o!#3X3Ufm!#3X7r!#3X@f0Q3OQ3Tp,3Hs!#qv$BQ2Up,2spO2S3VQ1B!$'m$3NO2S3W!z9%tt!|i1!w6%z!w0,XQ!$6c,3Y!sT'q!s=+Q3EQ3Fg00=MS3Z!|7,!x61!|+-2GO!{t4[!#8U%!#n\'Q!sq,!yk$!#49'IO2S3\!wi%]O2g01A<!#3&0FQ1~O2S3^Q3<Q1~Q!{z,:!u;%_O2S3`!sb$;b!sb02NQ!#42-a!tI$A!#51,HO1S3bO2S3c!v^%mc!}U-2MCO2S3dQ3<!s3$!ss0eO2g032:Q1bfu!y4/f!y4$g032\S3g!xb$@Q!s<%3Q1a!s1&!vp$!yq$v!sc,!yn&`Q!s^+1bfw!sF1!#;`>|Q1^f{!{-8f!zn9{!zn31bfz!t?,fy!zz8~!zzB1!u4,x!u42S3hg01\DS3ig01\eS3jg01]nS3kQ1Vfzg01_5S3lf{g01`:S3mQ1@g01`WS3nQ1@!~k$!s0$Q1s!s/&2V!s/&!xJ+!s5$fx!s-%!x&&!sZ%bp,1K!wu/o!sS&y!ss'7!sj/Q1F!s/<23!s8'~!sSE!s\,A!s8+g01EJS3pQ1@O1O3!s$9S3q!s93g01a7S3r!s0$b?S3sp,1tg033?!t#$!}%&!w5%tQ!s%-O6S3ug01cNS3vO4S3wO3S3xg01dSS3yg01PXS3zg01e\S3{g034!|y%;O1S3|g01iiS3}g01fNS3~g00DIS40Q!s%~!s%9g00DhS4!#3u$42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4Xg01gWS4Yg02DSS4Z!#Co%O2S4[O2S4\Q4YQ1FO1O4S4]Q3pQ3jO1g015?S4^!xa$qfyQ!s_'2S4_!s;$LQ1@f0!xv%4`i221z!}Y$2g01CbQ2SQ3MO2Q3<Q1FQ2S!#>h%F!s</3N!#F[&!s+%!sH&2SO2S4ag01DJS4bg01Df!sv%f1O3pB0000i232Ha!t?$3Q4aQ4b!t,'!sz/123Q1Qi246__sat1pB2124i25!s6%2!s6$5S4cQ4bp-0Q1@Q3pg01EjS4d!u{$FVS4eQ!s3&G6S4fQ1@f!u}$gg01GTS4h!|p$g01H2S4ig01HVS4j!s;'IAS4kg01I`S4lQ4lg01J@S4mg01KDS4nQ!sQ&Q4kQ!sG$Q!sB%hS4o!#4K$V^S4p!s1%M]S4q!wD$3O2S4rg01LSS4s!}O-O2S4tO3S4ug01kVS4vQ!sF&FO2S4wO4g01N@S4xO7S4yg00c9S4zQ4lO1Q4i!t]:J`S4{!sB7Q!u89Q!u3$Q4tg01M6S4|Q4rO4Q!tC%}g01N`S4~!s`7f3O6S50O7S51Q!tf+!t3>g01RCS52!t>$r!uc&!zl+O3S53Q4vQ4w!tN'54O8O8g01OD!s|,mO2S55g01Off0f2g011oS56Q1`Q3zO2S57!{X$`g01Q8f0f2O2Q3zO3dg01Qd!v~%f1O3O4S58i264__ff!yu$6i278__varmap!s8$7i285__wit!s5$8i294__x1!{4$9i2:4__p!s4%:!zT&!#;8'0!#;8259Q1AQ1Df2O2S5:!sP'qf2!}i-5;!sS&<!|}/!|/$9!s+$:f0Q1Bf{!#O`,f{f2fyO4S5=i2;7__arith!u$$;i2<;liafast_de!uL%<g021JQ4_!#Az%3|O2S5>O2S5?g022JS5@Q4_Q5>Q!|~1!|l$Q!|t&Q4gQ!|`&!zL:Q4yQ!znAQ!yP/!ztWwQ4|Q53!yG&!sSA53g022mS5Ag01RfS5B!si$!zD$2SO2S5CQ1<O!ss'O7S5DO8O8Q55Q58!y8%!y+%!x{%!xs%!xk059Q5:!#F/+5;!#6?$5;Q5>!#AP$!xB9Q5=!wu%!wf%O3O6!y5&5?!x~&Ee!s8%g01lZS5FQ3wQ4\O2Q!s1&!#8h%!|U$GeQ!#A}%!sA$]O4eg0245Q3jQ3xO2S5HO6g024VS5I!sN+3nQ3jQ!#9O+O3S5JO4S5KeQ5Kg025^S5L!sj$!t'${Q3lf|Q3m!y3$n!#BsQ!#BF%!#Bs-!#Bb'zQ!#@{4Q3rO3Q3uQ3vO4S5MO3S5NQ5Jf0O4Q!u<%{Q5MQ!u%%OeQ5Og026mS5P!#YZ+}Q1pO2S5Q!#]g4}Q1!v8$R!#bE-S5S!sK3!|:$T!$D7$5U!sD22!~9$V!$D7$5W!sD36O2S5X!$D7$5Y!sD3:O2S5ZQ1Sf{!tJ%[!sH3<O2S5\!$D:$5]!sD3DO2S5^!$D:$5_!sD3IO2S5`!$D:$5a!sD3OO2S5b!uq1c!sK3RO2S5d!vY$S5e!sD3TO2S5fQ2WO3S5g!sD3YO2S5hQ2\O3S5i!vs3!t$$jQ1Sfz!tJ%kQ4bO2S5lO2S5mO2S5nO2S5oO2S5!x0$qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wO2fqQ5PQ5SQ5wfm!s1$UQ5vfi!s1$WQ5ufe!s1$YQ5tfa!s1$[Q5sf]!s1$]Q5rfY!s1$_Q5qfU!s1$aQ5pfQ!s1$cQ5ofM!s1$eQ5nfI!s1$gQ5mfE!s1$iQ5lfD!s1$kQ4bfCQ1QO4!s$=!v1,5QQ1S!~5$lf}!|m[z!|m>{!|mExQ3~Q4QO1S5yO2O1S5z!|>/!|4$Q5FQ!sO&UO1S5{!sO%|!sO0T!sO1!#I94WO1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O2!#lb05V!s|0!sQ%5!sL4X!sL0!t3$66!sL4Z!sL,4X!sD4\!u6?!tm%7O1S68O1S69O1S6:O1S6;O1S6<!st4^!st-}!sw$PO1S6=Q4YQ2EO1O2S6>!s\4`!s\0!sT&J!sT%?!sT4bQ!wI2dQ!x'2f!uJ1RO1S6@!sn4h!tD7[!tD%A!sT4j!sz1TO1S6B!sL&4b!#_g+!s$5S6CeQ6Ceg027HQ5xf}Q3ng028QS6DQ1@g0291S6EO2S6Fg02::S6GQ1@Q6EQ1oQ5yO4Q3nQ6FQ!s=,wQ5{!s=6{Q64!s=521Q65!s=65Q66!s=69Q4X!s=6;Q6<!s=6CQ6>!s=6HQ6?!s=6N!u-82Q!u\82SQ6@!s=6XQ6A!us6PQ6BO4Q3pQ6F!#Ve<O3O3S6HO3S6IeS6JQ6IQ5PQ1AQ3IQ3<!$ir=!s%~!s%a;O1O1S6K!#b}36L!s93!s$qS6MO1S6NO2S6OO2S6!vf$1!#cU'sO2S6QQ3<Q1sQ!sM%RO2S6S!sM02VO2S6TQ3<Q2V!sM&UO2S6V!sM0!#br,6WQ3<!#8_,>O2S6XO2S6Y!sY/f{O2S6ZQ3<f{!xB&3=!u-%[O2S6\O2S6!#?L$AQ!#d+,!sD%^O2S6_!tQ1oO2S6`!tK$o!sM&aO2S6b!tE0|O2S6cQ3<f|!tE$9O1S6dO2S6eO2S6f!t=$@!vI1FO2S6g!#W3%!t$%hO2S6!#?0$AQ!sB+!u>%6M!u>%jO2S6kO2S6l!sL$l!s|023O2S6m!vx$3!vx&nO2S6o!uk'!#h:&!sB%pO2S6q!t@9!s%%!$nz,6rO2S6!xQ$t!sY3!su%uO2S6v!s?$!u=4!v-%wO2S6x!u&1AO2S6y!u&$A!so&zO2S6{!tf66LO1S6!w6$}O2S6~!#B4$70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BQ5PQ3IQ6O!#PIb!#Ot[!#We+7CQ50O7S7D!#Ps'7C!#O6HS7E!#T~&!zu'0O!%%S$7FQ1G!#O%4S7Gf!#^U$!#uE:!${?-O1S7HO2!#qk$7Ip,1Sf?O3S7J!#On-!vby50!#S-A!#Z?07HO2O3Q4|Q!#S7$5CQ10Q3LO1O3S7K!w3+LO7S7M!#[OGQ4rQ5A!t-&!{&$7N!sn+O!#SxO1Af1!w<%f0Q!vq+O2S7PQ3<f1!t,&Q!#Y>73!w?-R!#T//4S7SQ5PQ6SQ7A!s/$QQ6R!wV+!tK'@Q3nQ4dg02:ZS7Tg02;FS7U!#@D$;oS7V!ud$!t^$WQ!s?$Q!s:&0Q41O!yf$X!s9'!s4$YO3S7ZO3g02<XS7[O2!xh'O3S7\!xm'g02=DS7]!s_$fQ1@f!t3$^f!s@$bS7_!wB$O4!|wx!x#$3XO2!}#$!#cn$!%#-%2S7`!x:+aQ!#aq94O6S7bO7!#[fB!tl:7C!t#;5O6S7c!t#/!#\-E!{W'7`O3S7d!u5+e!#[EDi2=4__x!#uJ$=!zY%i2>4__p!s:%>!yE0!#3T$3Xf1O2f!$95&Gf4!#k:'1qf2f3O2S7f!#[u;=!{#%!s+$>f0Q7IQ3]!#}O'!{9$<f?O6!#3Q7!t]1!{#&Q7T!z\1!tP$gQ!{1'>@S7h!s1&i!s\$FO2S7iQ7WO3S7jQ7ZO3O3Q!zm1!#4Y'!ze%!zk/!t-$kf2Q!zf+f1Q!zrc7c!{4X!xm%7`g02?RS7lQ!{H,!u\$m!{H'7O2S7n!u_$4|!sI'[O2!yF+o!|\YtQ4|Q7n!sm+p!{C;6O6S7qO7O7!|H\!t$:7O6S7rQ7L!|HK7dQ5AQ!#7],s!#dYI=i2?4__x3!s4$?!#7s%!|8$i2@4__p!s@%@!zj61Af3!#=#&qf!$,y%f!$6|$!$,B4!#5h$tf4!#Pv$Q1Af6!sa+!#8y,Q3<Q7fQ6N!}#B?!},/!s+$@f0Q3IQ3\Q3Y!$-J,!}?38!#9Q0Q5PQ6VQ7@!s/$TQ6U!#Ab~!#Ab:!#im$UO2S7u!#Am/Q50!#6=P4pQ!#6=%uO3S7v!#j^&!#=]PQ1BQ2U!#BD&!#5d&bf1!ts&w!#x{/!#=Z,Wp,2sp!$56$O3!#5J7Q!#Au~!#Au24r!~,$!#AO&!|_Lv!|_0!#A;Vf0!{8/w!{81!vR0V!vR<O4S7x!zW$YQ7?!s/$WQ6X!z`~!z`BN!#?K%!z]9!#IFJ!y}1N!y},G!v?9c!#SE'f:!yk~!ykR!#9i%bO2S7y!yvR!#HA-3>!#:S,z!z%[b!z%&f!#Va%7{!vj9a!vj<O4S7|!yz$]Q7>!s/$ZQ6\!w%%Q7EQ!#Mj%f}Q1IO2f}f{!wS~!wSX1I!vi+O7S7}!#LnU[O2S7~!wV'80!wVZ!%ZH$S81!#Lf%[!~[:!#R+$}!vm7O4S82!wM$_Q7=Q5PQ3dQ6^!wV23ep,2MC!$@u$!sg1S83!#M:5!#K|+!#D8&!#Co$f!s632Q7^O4!#D-\b!w<Hq!yC$7O2S84!w<+5!#KR\c!tDA84Q4|Q!}f+S86!t9-80!#AmJ!#A_-!#Jq1f!}<$0f!$H-%Af4Q1Bf2!}X-2!x}1!#Jm@3aQ3d!}j+!xZ$f9f:!#Jn0!#@U%bQ7<!s/$`Q6a!}Db!$2dI!#?\&u!#?N\!#DO&!#Zq&87!#?V-!$6]+88!|R<!$D,$IO2p,1Kp,2HK!#4Ho!#3OKuQ5AQ!#3D'!v&P81Q3<Q88!#31@!v'%p,1K!ub<O4S89!xt$fQ7;!s/$cQ6e!x}m!#=|Q87!#=n:1Bf~!$^1-8:f~f|!#4r2;!#5G%1!$4bb!#8QKd!#<~+8<!ubCQ!$3/$!#84$d!x%1f0f~f5O2!we1Q5PQ3@Q7:!s/$;Q3?!#7L2!#<&k7DQ!#Zv/!x%L!#5/2AQ7F!#Xp$!x96!#4Z+BQ3?!$N&'fDO4!up/!u\|!#>w<7zO7!ux2z!ux\1Af1Q3<f0!#C8$!#[x$!#BE6!v-0;!v-<O4S8=!}V$iQ7!}h%gQ6hg02@5!tA$Bg02@c!s1+AXO3Q1FO4S8>Q56g02B=g02BcO2S8?O4S8!#Qz$lQ78!st'kQ8>Q!sC%A!sC'7Q!s2&oQ76!s/$mQ6n!#Jr~!#Jr?3C!#Jrt3C!#JrCHQ23fC!#3s2B!#Ag51!#_}4!#gd'h!s+$iQ7XO3Q7Y!#_]J!s+&^f3!#_Y,3!#_e0!sO/!#Bp%3Q7k!sO1O!#`+^!wb?!#e\+l!tP$m!#VW&!#_c$8O2S8C!s4'yO2S8D!$$=$!#M0,G!#6F,E!#CX\q!#CXADQ5AQ8C!t9+F!yT/O!#CXO?!~[:!#^-,!#oC%3EQ3!#@0$!#^0$O2!uf%2Q1Af5Q3<f3!#^I&<f2!#]eQf0Q3@Q3D!$]M,!$oL'3fCfDO7!#3O0!}|$qQ75Q5PQ3^Q6p!#JD2`Q1~f;!#Nn~!#NnM5A!#tl/1:O1!$Hw,!x'0!#N;R!#7F$_!w@$!#sn:^!v&6!vb&tQ74!#6:&s!#6:&!s7$vQ73!s@'u!s@0iQ72Q!#6z%xQ71!sL'w!sL0{Q70!s/$yQ6z!#EfbD!#HjN!#y812@O2O3S8G!#E|V7F!#p$+1!sq$S8H!#F-6Q!#|&o!#zhJ8G!#`E\7PQ3<Q8H!#`79Q!#z22!x;$~Q4b!x^'}!x^+!$DJ2S8IO!$DY@!$$e%g02E1S8JQ3lf~!$D[Z{Q!$D[<|!$D[C8KQ4PO2S8L!#c@$8L!v/$!#l=%!$-w&8JQ8KQ4QO2S8!$b6%8M!sO>RO2S8N!sO&N!sO>SO2S8O!sO&O!#BH%!sO7TO2S8P!sO&PQ6[!sO;UO2S8Q!sO&Q!sO>VO2S8R!sO&R!sO>WO2S8S!sO&S!#JN$!sO75}O2S8T!sO&T!uC=5~O2S8U!sO&U!tI=60O2S8V!sO&VQ6j!sO;1O2S8W!sO&W!sO>2O2S8X!sO&X!w`=63O2S8Y!sO&Y!sO>7O2S8Z!sO&ZQ6r!sO;8O2S8[!sO&[!sx>9O2S8\!sO&\!v=>:O2S8]!sO&]!w`=6;O2S8^!sO&^!zN>0Q6;O1S8_O2S8`!sW&`Q6|!sW$!$G2@!s$/S8aeQ8aeg02F6Q8KQ3nQ6Dg02G@S8bQ1@O2S8cQ6GQ!s4$Q4PQ6NO4S8dQ3nQ!s@0Q!s@&e!s@4R!s@&f!s@4SQ3>O4S8g!s@4TQ6[O4S8h!s@4U!s@&i!s@4V!s@&j!s@4WQ6dO4S8k!s@35}!tP&l!s@4~!st&m!s@360Q6jO4S8n!s@41!s@&o!s@42!uz&p!s@43!s@&q!s@47Q6rO4S8r!s@48!sZ&s!s@49!u+&t!s@4:!uz&u!s@4;!st&v!s@38_Q6|O4S8wQ3pQ8cO1S8xO3!s$IS8yO2S8zeQ8zQ5PQ!#_?+FQ!$y;$Q!$x~0Q41f0O8S8{!{6&{!{6&S8|i2A1xpB112!{r%!srE!$5Q$!sw%}!sw&}!sw+~!sr%S90!suJ2!sp$91!sp%91!#jh&92!sp'3!spJ3!sp%4!sp&4Q1CQ6KO1S95!sx%6!sx'7!sxJ4!sx%8!sx&8!u\'99!sp':!spJ5!sp%!$gx%9;!#4Y%!sm'<!smJ6!sm%=!sm&=!t_+>!sp'?!$DS$9@O2S9AO2S9BO2S9CO2S9DO2!$2d$G_S9EQ3tf0O2S9FQ8|epB012AQ5PQ90Q9DQ1@Q9FQ8~!s?/3Q9C!sg%I8!sd&Q92!sH/7Q9B!sH%J@!sH+6!sH/:Q9A!t'&99!s?/<Q9!&MG$2KY!ur6f0O7!sT-?!#aX%9Eg02M6!#Yg%!t=$>!s|'!#Bt2!w&2g02NJS9GQ3lp+01A!#B]Z}Q!#B]<~!#B]C9H!}T%3S9I!xD&I!xD&!}L99GQ9H!}<-3S9J!s_&J!s_G2!sZ%K!sZ&!#je$!sZB3!sZ%!#DP%9LQ!|`%!sZ@4!sZ%!#D[%9M!tjG5!sZ%!#Df%9N!|40!sZ:6!sZ%!#Dq%9O!t61!#=G2S9PeQ9Peg02OP!xh&@!xh[|!xh>}!xhCQ!#<921Q6|!s=6!xW%!sB92Q1I!s=63Q95!s=64!sk95Q6d!s=66!sT%!#:532S9QeS9RQ9QQ1Qg02W6Q1V!vf%9HQ3p!#@u$QcS9SQ1`O2O1S9TO4S9UeS9VQ9Ug02X@S9!%:8$Q1Vg02YMS9XQ4:!v[$`Q3zQ3pQ1`O1O3S9Y!s3$?Q6EO1O1S9ZQ6HQ8yQ9Tp+01B!w~U~!w~=!x~&!x%4S9[Q3r!x&%Q1]Q1^!#3:$1_g02ZfS9!%1T$dO1S9]Q3nQ6EQ3~!x%%!s4,!$JT%!s9'6@!sB-3!sP04!s405!s406!s407!su,<!s=-9!s=,A!s/'B!sF-<!sk0=!s40>!s40?!s40@!s40A!s4+5y!s/'{!t='>!s/'6!s/'?!sS<4[!sJ'4!s/'5!t6-L!tD0M!s40N!s40OO1!zB$E!$dS@!s$GS9^Q3pg02\0S9_O1Q40Q8_O1S9`Q!|<%!#H{'!#Hj'!#HY'!#HH'!#H7'!#G~'!#Gm'!#G\'!#GK'!#G:'!#G%'!#Fp'!#F_'!#FN'!#F='!#F+'!#Es'!#Eb'!#EQ'8w!s/&!#3w/j!#3w=!sB72!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=%!#M]L!s$cS9aQ3pQ9S!#3x%DQ9SQ9S!#;7$b!sA2!s%&EQ1@O2Q8bO2Q6!&\y$9cO9S9dQ5JQ56!#<&$]7S9eQ4e!%1>$2S9fQ6GQ!s9,Q!sU$O4S9gO2Q1LQ9fg02^AS9hQ1VQ!#<8%zQ9YQ9Zg02_CQ1]!#;{$g02`PQ1@Q9[O2Q9TO5S9iQ!%2Q&8Q9gO3dQ57g02a0S9jQ16f0O1Q16f1!%SW%LQ16f2O1f1f0O!%cH$@g02aNS9k!#ok$Q!s/$!%4<$9l!#e1$!sN%Q9k!&h3$!s/%0O2!sh&6f3O1!sA$!%P^%S9mQ9!%P~$6f4O1!&nx$!sB%g02b8f2!tO%f0n20!%R,&12!s-%0i2B2b!$Za$Bi2C2b!%==$Ci2D1n!s1$DS9nQ!uW49mpB112B!s+$C!s+$DS9of0Q1<Q1^Q1SQ1]O1S9pQ56Q1@Q1]!wI%!uR$!sK%!uT$Q1<Q9pO2O3dO4i2E1HpB212ES9qf4f3!u4&L!%Tu-g02b\S9r!#Em%C!#EmY!#@Q%!#@p>A!#K]Dsg02cbS9tQ9dO1S9uf!&Hg&!&mm%Q!&mh$2dgS9vg02f0Q6Hg02g9O2S9wQ9uO2O2Q1kO3S9x!%#O%1mQ1Mp+01E!y5'y!#k@,0!u{%h=S9z!#E&%BQ9sQ9dO4!%X20!v>%!#Bc$BQ1_O5S9{!%X;-SQ5FQ!u;$iBS9|!u;&}O2O1g02jES9~Q9s!se$g02kMS:0!sJ%:1O3!%X\%!#JP$!yC$1O2!%Yg/!wk+D!wk^A!wkAB!wkD:2Q!w^0!w,5!&ND%S:3!w,2Q!w$+CQ:2!w$:D!w$&!&O\$S:4!w$4:2Q!vs%Q9~Q:2!sv&!va9!%]H<!y#$!t:&D!t:&!%]Q/e!s@,!uc&!%];$!tk&!$>0&!vT$O!%]A5p+01G!%]D6S:6O!%eC-!xL2F!xL^C!xLAD!xLE7!xLCH!xL'8!xL<EQ:7!xL:F!w8&E!w8&9!xL57!xL/7!sv&!xL3!vP0G!vP^D!vPAE!vPE:Q9uf1!vP6M!#:-$!vV&I!vV';!vV<FQ::!vV:G!vV&F!vV&<!vV+1!vV':!vV/:!sv&!vV1!{tAI!t2&H!t2&=!{t4H!{t9G!{t1F!{t;K!{t9>!{t0!xD+I!xD^F!xDAG!xDE?Q9uf3!xD86!xD-L!xD'@!xD<I!uF&J!uF^G!uFAH!uFEA!yo:J!xc&I!xc&B!xc+4!yo'A!yo/A!sS%!yo4!vD47!vD-M!vD'C!vD<J!vD&K!vD^H!vDAI!vDED!vD:K!vD&J!vD&E!vD+5!vD'D!vD/D!sS%!vD0!}3AM!t0&L!t0&F!}34L!}39K!}31J!}3;Of1O2S:G!}65H!#:+0!x519!x5$:GO3S:I!x+<M!x+&N!x+^K!x+AL!x+EJ!x+:N!vz&M!vz&K!vz+8!x+'J!x+/J!sS%!x+2!ue-N!ue&O!ue^L!ueAM!ueEL!ue:O!ue&N!ue&M!ue+9!ue'L!ue/L!sS%!ue-!ziAQ!t-&P!t-&N!zi4P!zi9O!zi1N!zi;S!#8v8O!#8v0!wS'!#jp&Q!wS^N!wSAO!wSEP!wS:R!vK&Q!vK&Q!vK+<!wS&!u4%R!u4^O!u4AP!u4ER!x~/R!t~%!x~0!uM3S!uM&R!uM&S!uM+=Q1S!#hb$:T!sH,O3S:Uf0!#u{&!su$!s[3!v&+S!v&^P!v&AQ!v&EVQ9]!v&+V!wb&pQ9_O1O3S:W!v2<T!v2&!&Uj$S:X!uU+>Q!v&%!&V+&!{@%ef0O1Q:UQ9nQ!#UD'eQ:T!#U<&d!#U<2e!#U<':T!#U<%!#U7$!|P'!'B|$d!#p2$lQS:Y!s7%O2dO3Q:TO3Q4^Q1=Q:T!sV$!u93V!u9&U!u9&Z!u9+@f0!s?,O3i2F1b!x<$FS:[f1Q1ef0O6!sx5U!sx&T!sx&\!sx+?!#33%!s@%O3g02m4S:]!#4$=W!ss&V!ss&^!#4$3V!#4$8U!$ex,:_!tD$!#4':Y!#4'8`!#4'&f@Q5P!{$'!v>-!tO&U!tO1@!tO&T!tO/a!xz$O3S:b!tR02_!tR&X!tR5S:cO2S:df0Q5PQ:bQ:c!tV$!%c[,@!%h8$:e!%d]$:f!sD3xO2S:g!%eH/:hQ1AQ!',4$!'+t$!'+\-2fQ1SQ:a!sQ%iQ2zO2S:jO2S:kO2S:lO2S:mO2S:nO2!t90RO2S:oQ1S!ua%1O3!u,$fQ:n!z@&!u`%V!'9'%=!sd%f0!u2$!yo'pp!#A}$ef8Q1!#^;$`Q1iQ1p!~0$hQ2:Q3pQ1h!to%q!#|_%6!t:$hQ:m!t:3x!t:2!v$,!tA'rp!#MO$gf8Q1x!tA-xQ!t-12aQ:l!t-3|!t-120!t#'p+01BQ2`f8Q1|!s|-|!s|3cQ:k!s|2!'HC$!s|-4!s|'f}Q2bf8Q22!sy,22!sy3eQ:j!sy36!sy28!sy+yQ2df8Q26!sy-6!sy2!xy$g02mN!y<,!#7d'V!#7d]S!#7d@T!#7dBg02mlQ9^Q2:!t|$1Q!'CD$!sb$!%~5+1S:s!'>o$1!u\$=Q:s!uR$!{]+:s!#6%'!sh+U!sh1t!y`1!~G&!&aQ,!ym,!t3&1SQ:_O1S:u!|<+:tQ:uO3eQ2{f0O6i2G1ApB212G!x%$hQ2y!x%3<!x%2B!x%+qQ2gf8Q2<!x%-<!x|3jQ2x!sy3D!sy2F!sy+mQ2if8Q2D!sy-D!sy3lQ2w!sy3I!sy2K!sy+iQ2kf8Q2I!sy-I!sy3nQ2v!sy3OO2Q:rfeQ2mf8Q2O!sf-O!sf3pQ2u!sf3RO2Q:pfaQ2of8Q2R!sf-R!sf3rQ2t!sf3T!uI2W!uI+]Q2qf8Q2T!sy-T!sy/!sp2Y!sp2\!sp+\Q2sf8Q2Y!sp-Y!sp-O!$TN:!#471R!#5?3+01T!zP,f[Q:of8Q1!u|-1!u|/O4Q:be!#:=$f:f1g02o1f1Q:qQ1jQ57f0O5O2i2H2Hr!sy$H!s+$0O4S:vO4O4i2I3Hms!{3$I!#@4$i2J4__rc!s4$J!sV$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#ps%!sF$Ei2L3Hf!t?%L!sSEM2H!'[8$M!sRC!s+$1!sL'0!sL-12A000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc0!s4$Si2T3Hs!v$%Ti2U2C!&:~$Uf0O1g00b`S:wQ3hO1Q3i!&%z$Q3yQ1kQ3{Q!&<D/:x!#vH&!xr$@Q!&<0$:wQ4`O!#t/$2!$]o`g01k2S:y!$]i8yO6S:z!$jUB!$}0,!so:54O6!&-ySg01l=S:!$u5%S:|Q5:Q5<Q:!$uG+!s+/!$^f+!&-{0Q5?Q!&3F7!#:e$!$pd/gQ7Z!$pNI!%3i+!$pX&!%Q3,!%Q50S:}!$b=B!w'E!%4RZ!$p-$XO2S:~!$p$,:!%9]-;0!tLZ4}!%:xF:!%:'';1!$j{,!&4|$!%4\O!x#+:|!$os&f2!uC%2S;2Q1AQ7t!s;$f3O2S;!&fu&BQ!$gW$3!&:x,;!$NU%;4!&5c8!yl1!%5'%f0Q38!%+`'f{f2fBfy!%4y13O6Q:wQ5EO1e!s/$GO1!&5X/:xO4eQ5HO6Q!&5F3!~Q,O3S;5O4S;6eQ;6Q!&5A$5NQ;5!&3j2!sM%7eQ;7Q!%va'6PQ7BQ!%bUB!$y[?g!$yd,YO3S;8!|'4S;9!|-Ik!$y'-S;:!%Z@P!#4O:!z;@p!y@$~Q4tO!&CO0O6S;;!}#[aQ!%aF0!sdQCQ7q!%Yc\!ue@t!|z2<Q7r!$tz-e!|}%!$z'[B!%Y<:!&E8&2!#GE+!&[X$!#7b';=!}=&3Xf2O2!%b~$!}N&!s7$6!s7,!%<:%5O2S;>f8O2S;?!}x,4!s?%@!}e:!}k7!%Y^88:!%cn$f~!%YW05f<f?f|O:!#9:/!|@1!uu1!|F5!%cz$4O2!%''3gO3Q;8O3!#9[Ik!|N+!%cm$4O2S;Af4!#9`:!|UC!{\]q!s@<!%c';7p!z?$!%b;t8O6S;B!%b;1!t#P;<!t&;9O!%Gu-!%bd$!|BQi2V4__x4!s4$V!|P5i2W4__p!sF%W!yj<!|d+3!|d;!%'n$!|D&qf2!%cE%!#wZ$!%cE53!|v%!sE$1Af8!s^+!%cB-!sY16O2f:!#;m%@!%+q6!}+CV!}25!s+$W!}8%!%cs&f~!%cu9!}D'<!#<O/!%cy,!%\K-!%UR-!%Q-7!%P\0!w80!#:e4!%Pb1;:f3!%P]I!#:K\!#C4$2LO2S;C!#:V6!}u[cQ!%QH^qQ!%Ps/!#:Ss;!%5Q&!#:P0!%R'$!#:Pu;=!%R4$3<!%5S&!%l;&f3!%RD&;?Q3<f4!%RG6!#9aU3aQ3df~!#^T'p,2MCf5f9f:!#9b2!%Rh-!%Lu7!%Jn&!uL0!%Xb,!#K4f!#J0[7cQ!#I[/8<!#I[SB!%:Y3:|Q;!wi$5Q;3O2Q3<f3!%Kq0!#I%=!wS%f!%Q4-f~O2!#I>/~f5fEf|!%:36!%LV$!%Fe-!%E{-!%EjC!%Bn0!#>wB!#H?'j!%BiV!#>U,f4!#?%+!#>l3!#Hu54Q;A!s\%!%BvL!#?3^!%B+^rQ!%AW/!#>8S;B!%B=3!#3jUV!#3pG!#3s'5!#<\%1!%BV+2!%y@'!%BV+7Q3<f5f!$66';>f9!{W%4!#<mi!#4>%!%B{/!#4G,Q23f5fCfDf|O;!{t2!%8R?!%,4%Q!$~D%!$kU$9VQ9UQ!$jw+Q!$jr-1kQ!$jr+;DQ!$je3!$iX;Q!$iS%fO1S;EQ9^!#}Z&Q9`Q!$XS,!$XC,9cO9S;FQ;5Q56Q!$Wf3!s@$O4S;GO!$Wf%Q!$Wa1!to%!$WA/;G!$WA$Q!$SH<Q9rQ9sQ9tQ;FO1S;H!$Qk7Q9vQ9wQ;HO!$QW';IQ!$Q@3Q!$Q;0;F!$,j'!$Py7Q9|!tD&J!$%%&!$Po%Q:0!s@&KO!$PjH:2Q!u20;IQ!$O$B!tm-!$Nf8!te,!$Nf&!t]:!$3x5!$NL0gp!$NL-!$MX::7!u:5!$KnA!u:/!$KT7!u:-!$KT%!u:4!tL':Q;H!$J%,;IQ!$IdB!tL/!$IJ7!tL-!$IJ%!tL2!vX7=!vX4!$I0'!$H<4:?Q;H!$Fi,;IQ!$FL?:A!u+0!$D_7!u+-!$D_%!u+4!t:+!$DB>:D!t:0!$BU7!t:-!$BU%!t:0!v>7F!v>4!$B;'!$AD4;IQ!$A0?:J!tr0!$?C7!tr-!$?C%!tr2!$?C/:L!sx0!$=V7!sx-!$=V%!sx-!uj7N!uj4!$=<'!$<H<:P!tX0!$:[4:R!tX/!$90%!tX0!s`%!$8n2fO1S;!u/$!$8n';M!$8nD:VQ;E!t=$!$7-2!$6l/!t$%!$6l6;M!$6l/gQ;LQ!$6l%fO!$6l1g!$6l';L!$6l=fQ1QQ!$6g%f!$6g$;L!$#d';LQ!$5v$g!$5v,!$5\0!wS$!$5\&Q!$5W4!$5=0!sT$!$5='!$4FF!sX$!$4F':df0Q!#x1$!uD$!#x&%!s+$!#wz%!s+$K!#vqGL!sLH!#wec!tl$N!s+$O!s+$P!s+$Q!s+$!%RQ$S!s+$T!sp$Uf0O1n10212F12001021112N1112D!sN$F!s+$0i2X4Hmc'!s4$Xi2Y2H!#xt$Yi2Z4Hst!'$L$Zi2[4Htt!sN%[i2\4Hsp!s4%\i2]2_!#|+$]i2^3HS'!s3$^!uE7!uk'!#|=$_4Hex!t1%_i2`5Hbas!tN%`i2a3Hml!s3$ai2b3P1!#x[$bi2c3P1!vW%ci2d2P!xp%d!t>?!#|>$e3P1!#Fk$e!sSEf3P1!#G:$f!sSEg3P2!tU%g!#}mDh3P2!s3%h!sSEi2P!u%%i!sREj3P25!s3$j!u%Ek3P2!vq%k!sSEl3P2!%=a$l!sSEm3P26!s3$m!sSEn3P2!#a_$n!sSEo3P2!$+0$o!sSC!sF+0!ss;p2Hh!s2$pi2q5Hbits!s5$qi2r1!s@%ri2s4!s?+si2t1m!s1$ti2u4reg!s?%uo").
Qed.

Goal True. idtac "l3 OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma i3_step : forall regs m1 m DL OL bits n h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 1 <= h <= 573 -> 1 <= n < 65536 ->
  0 <= arr_get HP (h - 1) < 573 ->
  I3REGS regs bits n h ->
  let m_ := arr_get HP (h - 1) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6e8)) : word) m s6p_rom)
           (mkst R (if MC <? m_ then ((waddr! (AddrP.f_build_tree + 0x6e8)) : word) else if n - 1 =? 0 then ((waddr! (AddrP.f_build_tree + 0x6bc)) : word) else ((waddr! (AddrP.f_build_tree + 0x6e8)) : word)) m' s6p_rom)
    /\ GI m1 m' (if MC <? m_ then DL else if arr_get DL m_ =? bits then DL else arr_set DL m_ (wrap16 bits))
                (if MC <? m_ then OL else if arr_get DL m_ =? bits then OL else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_))
    /\ (if MC <? m_ then I3REGS R bits n (h - 1)
        else if n - 1 =? 0 then O3REGS R bits (h - 1) else I3REGS R bits (n - 1) (h - 1))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC RFC.
  intros regs m1 m DL OL bits n h HG Hbits Hh Hn Rm HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL C0. open_ciT HC.
  destruct HR0 as ((P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P22 & P19 & P18 & P2 & P10) & P11 & P12 & P13). facts.
  pose proof Hcf as (_ & HFf & _ & HfS & _). unfold dsl_SIZE in HfS.
  assert (Vh : hv HP (h + -1) = arr_get HP (h - 1)) by (replace (h + -1) with (h - 1) by lia; apply hv_get; lia).
  assert (Rm1 : 0 <= arr_get HP (h + -1) < 573) by (replace (h + -1) with (h - 1) by lia; exact Rm).
  cbv zeta. set (m_ := arr_get HP (h - 1)) in *.
  destruct (Z.ltb_spec MC m_) as [Cm|Cm].
  - run 10%nat [true] NoReads I3P
        [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
    exists R, m. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); exact C0] |].
    split; [unfold I3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
  - assert (Rm' : 0 <= m_ < tsize t).
    { (* [comment removed for export] *) pose proof tsize_elems as Hte2. pose proof elems_range as He2. lia. }
    assert (Vd : pb DL m_ = arr_get DL m_) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
    assert (Vf : pb FC m_ = arr_get FC m_) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
    pose proof (RDL m_ Rm') as Rd. pose proof (RFC m_ Rm') as Rf.
    destruct (Z.eqb_spec (arr_get DL m_) bits) as [Ce|Ce]; destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
    + run 20%nat [false; true; true] [RVal (EApp1 1 (EApp1 2 (EAdd (EVar 36) (ELit (-1)))))] I3P
          [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); exact C0] |].
      split; [unfold O3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
    + run 20%nat [false; true; false] [RVal (EApp1 1 (EApp1 2 (EAdd (EVar 36) (ELit (-1)))))] I3P
          [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); exact C0] |].
      split; [unfold I3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
    + run 30%nat [false; false; true] [RVal (EApp1 1 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EApp1 0 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EVar 42)] I3P
          [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; OL; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [unfold O3REGS, H2B; regsG HR Hfr | fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | split; [exact RSL | nf; frame_cells]]]]]].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi].
    + run 30%nat [false; false; false] [RVal (EApp1 1 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EApp1 0 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EVar 42)] I3P
          [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; OL; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [unfold I3REGS, H2B; regsG HR Hfr | fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | split; [exact RSL | nf; frame_cells]]]]]].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi].
Qed.

Goal True. idtac "i3_step OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma gb3i_ok_S : forall f X bits n h,
  gb3i_ok t MC (Datatypes.S f) X bits n h =
  (if negb (n =? 0) then
     1 <= h <= 573 /\ 0 <= heap_get X (h - 1) < 573
     /\ (let '(X', n', h') := GenBitlenModel.GB3i t MC X bits n h in gb3i_ok t MC f X' bits n' h')
   else True).
Proof using . reflexivity. Qed.

Lemma i3_loop : forall f regs m1 m DL OL bits n h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 1 <= n < 65536 -> h <= Z.of_nat f ->
  gb3i_ok t MC (Datatypes.S f) (W2 DL OL) bits n h ->
  I3REGS regs bits n h ->
  let '(X', h') := gen_bitlen_loop3i (Datatypes.S f) (W2 DL OL) t MC bits n h in
  exists R m' DL' OL', X' = W2 DL' OL'
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6e8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x6bc)) : word) m' s6p_rom)
    /\ GI m1 m' DL' OL' /\ O3REGS R bits h' /\ 0 <= h' <= 573
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC RFC.
  induction f as [|f IH]; intros regs m1 m DL OL bits n h HG Hbits Hn Hf HOK HR0.
  - exfalso. rewrite gb3i_ok_S in HOK. replace (negb (n =? 0)) with true in HOK by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). lia.
  - rewrite GenBitlenModel.GL3i_step. rewrite gb3i_ok_S in HOK.
    replace (negb (n =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
    destruct HOK as (Hh & Rm & HOK). rewrite bt_heap_get in Rm.
    rewrite (GenBitlenModel.GB3i_flat t MC ds FC DL HP 1 (K - 1) DP BC OL SL bits n h) in HOK |- *. cbv zeta in HOK. cbv zeta.
    destruct (i3_step regs m1 m DL OL bits n h HG Hbits Hh Hn Rm HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
    destruct (Z.ltb_spec MC (arr_get HP (h - 1))) as [Cm|Cm].
    + specialize (IH R1 m1 m2 DL OL bits n (h - 1) HG1 Hbits Hn ltac:(lia) HOK HR1).
      destruct (gen_bitlen_loop3i (Datatypes.S f) (W2 DL OL) t MC bits n (h - 1)) as [X' h'].
      destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
      exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + set (DL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then DL else arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) in *.
      set (OL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then OL else wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))) in *.
      assert (EX : (if arr_get DL (arr_get HP (h - 1)) =? bits then (W2 DL OL, n - 1, h - 1)
                    else (W2 (arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) (wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))), n - 1, h - 1))
                   = (W2 DL1 OL1, n - 1, h - 1)) by (subst DL1 OL1; destruct (_ =? bits); reflexivity).
      rewrite EX in HOK |- *.
      destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
      * rewrite Cn in *. rewrite GenBitlenModel.GL3i_done.
        exists R1, m2, DL1, OL1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|]. split; [exact HR1|]. split; [lia | exact Hfr1].
      * specialize (IH R1 m1 m2 DL1 OL1 bits (n - 1) (h - 1) HG1 Hbits ltac:(lia) ltac:(lia) HOK HR1).
        destruct (gen_bitlen_loop3i (Datatypes.S f) (W2 DL1 OL1) t MC bits (n - 1) (h - 1)) as [X' h'].
        destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
        exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "i3_loop OK". exact I. Qed.

(* [comment removed for export] *)
Definition GCREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw (S + 2976) /\ getr R 18 = zw T /\ getr R 19 = zw MC /\ getr R 2 = zw SP.

Lemma h2_loop : forall f bits regs m1 m DL OL h,
  Z.of_nat f = bits -> GI m1 m DL OL -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  gb3_ok t MC f (W2 DL OL) bits h ->
  O3REGS regs bits h ->
  exists R m' DL' OL',
    gen_bitlen_loop3 f (W2 DL OL) t MC bits h = W2 DL' OL'
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x6c4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x728)) : word) m' s6p_rom)
    /\ GI m1 m' DL' OL' /\ GCREGS R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb Hmc Hsp LFC RFC.
  induction f as [|f IH]; intros bits regs m1 m DL OL h Hf HG Hbits Hh HOK HR0; [lia|].
  rewrite GenBitlenModel.GL3_step. cbn [gb3_ok] in HOK.
  replace (negb (bits =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite !bt_bl_count_get in HOK |- *.
  destruct HOK as [HOKi HOK].
  pose proof HG as (_ & _ & _ & RBC & LBC & _). pose proof (RBC bits ltac:(pose proof (BuildTree6_6p.ml_range t); lia)) as Rb.
  destruct (o3_blk regs m1 m DL OL bits h HG Hbits Hh HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - (* [comment removed for export] *)
    rewrite Cz in *. rewrite GenBitlenModel.GL3i_done in HOK |- *.
    destruct (l3_blk R1 m bits h Hbits Hh HR1) as (R2 & Hms2 & HR2 & Hfr2).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3].
      exists R2, m, DL, OL. split; [reflexivity|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG|]. split; [destruct HR2 as ((_ & _ & _ & _ & _ & _ & P8 & _ & _ & P19 & P18 & P2 & _) & _); unfold GCREGS; tauto|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (IH (bits - 1) R2 m1 m DL OL h ltac:(lia) HG ltac:(lia) Hh HOK HR2) as (R3 & m3 & DL' & OL' & E3 & Hms3 & HG3 & HC3 & Hfr3).
      exists R3, m3, DL', OL'. split; [exact E3|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG3|]. split; [exact HC3|]. intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
  - pose proof (i3_loop 573 R1 m1 m DL OL bits (arr_get BC bits) h HG Hbits ltac:(lia) ltac:(lia) HOKi HR1) as HI.
    change 574%nat with (Datatypes.S 573) in HOK |- *.
    destruct (gen_bitlen_loop3i (Datatypes.S 573) (W2 DL OL) t MC bits (arr_get BC bits) h) as [X' h'].
    destruct HI as (R2 & m2 & DL1 & OL1 & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2). subst X'.
    destruct (l3_blk R2 m2 bits h' Hbits Hh2 HR2) as (R3 & Hms3 & HR3 & Hfr3).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3].
      exists R3, m2, DL1, OL1. split; [reflexivity|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG2|]. split; [destruct HR3 as ((_ & _ & _ & _ & _ & _ & P8 & _ & _ & P19 & P18 & P2 & _) & _); unfold GCREGS; tauto|].
      intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (IH (bits - 1) R3 m1 m2 DL1 OL1 h' ltac:(lia) HG2 ltac:(lia) Hh2 HOK HR3) as (R4 & m4 & DL' & OL' & E4 & Hms4 & HG4 & HC4 & Hfr4).
      exists R4, m4, DL', OL'. split; [exact E4|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "h2_loop OK". exact I. Qed.

End PhaseH2.
End Walk.
End FXG.
