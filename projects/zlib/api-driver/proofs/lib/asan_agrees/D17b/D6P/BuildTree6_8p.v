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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_6p BuildTree6_7p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_8p () := KReplay.lz_vm "#$3gC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vE>Z02C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=sd_max_length!tJ@1C=!tJT4D17b3D6P=BuildTree6_8p3FXG4Walk7PhaseH26O3REGS!t0~3H2B!wX82eq00C8!vuUPropExec4getrK!yfD!z{-!tL-4True01C9!tNT2E1:SymEx2Expr2zw!uT:x00I!uTU6CatSim6msteps00!z6V!w`$2DP5DPImg5psegs!w-`mkst!tV[3D6P6Segs6p7s6p_rom!~><4bool!}[>3eqb!sC=sub!x<Y9!x<%Tac6reg_in!ub_!{t/1p5CLOBIK!ugA2!uJ=add!#4#e9TreeModel4toff!vDY8TreesRod3STP!v@_:!so'6p3R6p!t\cEXP!#7Bvextra_base!x|k6p8ml_rang!syn:base!s{&!#:z<t!v@s8sd_elems!v;nEXP_span!{t=mul!yDY7BitsLib3BRH!z-ZDSLayout8dsl_SIZE!tu=pow!t3b=p_pending_buf!#9V8or00!t5Y6MemRel;sub_f!yQ$s!#3ko5tsiz!{Jl1p9STP!|Fq1p;!z|$!|GB8eqb_spec!#:P;7reflect00!#82+5Lists7ListDef6Forall02I!wrY!#::$8sidecond!xb\!sn'c_denot!#;pb3mkEC!v4;3app!#;:<list!#JK-!sF81!#=acNoVal!#4Nk1p3stF!|5f6ZIface8arr_make!wOdF0'K!yqi1!#@6A1K!#Q'?5Instr;branch_!sx&!#H,b4expr0;!snj3!snj!z|=3nat!sEC!v4k1!#PD?3C!#9,68eq_ind_r!#5K;>pow_pos_nonnegI!#MS<!#Hw<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uz$!#UO=!~r%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!}@%!t|D4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op2!#3o>!v=$!sF=!#[H&2!v?F5!t[I3!sqF3!uqE3!y$<8B!sm&!sH6!{q-CZ!sT$Checker_sound!#W`72eq01!srA=!sr0!sR6!|#&4find!}|<6modulo!sF<9mod_small!w0I5!vdE7!#Z-ded!#BiB1!#Ay_9scs!#Azh=!t^%_of_rev!xZ83and!#ABd7pins_ok!#4D<prod00I!#:6h0K!t6A!#3+6!#8b:2!yqD5Psatz06!sOK2!tLN!tx7!#9J+3!sD@1!t_K5!sOK7!|NE5!#>3+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#ME<;le_preorder!z%<:comparison!y?>!sL/2!~revv!|Qc8vb_goals!uO<3nat!#f,W!#J@2;LmatchModel8pb!#QZ%!u6X7TreeMem8hv!#SG[!tm@wb!#]grA!#__$view_bound'!#O%l8stree_dl!yhd3vf!#7<c8f!yi&!sodrg!zZ&!#:v^6region!#V_Z!t],;symex!#@O$C<!x&i!#s^,4stC8!#RP_9sym_state01!vQasentry!#<#Z!t]5!#Z{`3run!x'd!uH$!t]%!#Z~;6!#zS$!#|t=N00C!#w??;bv_unsigned!sPA5bv_eq!v7`7regs_ok!sk`6s_reg!}cd7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#Hc^!v-+_log!zNA4BvWf!#NW9x01!#Yl;tra!wtb6sr_ge!#K=c:!#{'$_sub!t{83not!#RrE7!#[`75False00".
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
  intros regs m1 m DL OL HG HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL C0. open_ciT HC.
  destruct HR0 as (P23 & P24 & P26 & P27 & P21 & P25 & P8 & P20 & P22 & P19 & P18 & P2). facts.
  run 10%nat [false] [RVal (EAdd (EVar 32) (ELit 2047))] BuildTree6_7p.HP6p
      [S; T; SP; E; 0; MC; K - 1; ML; BASE; 0; 0; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; 0] FC DL HP DP BC.
  exists R. split; [exact Hms|]. split; [unfold O3REGS, H2B; regsG HR Hfr | fr_weak Hfr].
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
  ltac2:(KReplay.run1z (kr_t_BuildTree6_8p ()) [] "#+itp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3nS1@Q1@g004LS1Ag004gS1Bg005CS1C!t>$f1O2S1DQ1Bf1g005aS1Ep,1tO1O2O2Q1AQ!sW$7?S1F!sR%G!sR$Q1CQ11!u+$1!s%-!tR&!u>%H!s,%IO2O2g007]S1Jf5f3f2O3Q!t^$9?S1Kf6f4!sG$:^S1L!uO%;8S1Mf6g00<9S1NQ15!t?'!vg$OO1S1Pg00<\S1QO3S1R!sh$=8S1Sf3O1O3g00><S1TQ1>!s%$Ag00>VS1Ug00?YS1Vg00@`S1Wp,2fxf8Q1NQ1<!t4$2!uM-2!s%C!t^$XO1S1YO1S1Z!uw/[!s,%\!s:,O1S1]Q!u%%^f7g00AaS1_O5Q!tW'0g00BlS1`!v#%CLS1ag00CiS1bf6Q!w}&O2S1cQ1FO2!u-4!wX2[!tK/!tO%d!tO&e!uj7!s+%!u%2f!sX&gn010!s#$20000f7Q1_O5!x<$Q1Jf0Q1cf!s5$6Q15O1S1hQ1LQ1`g00DFS1i!uT$EMS1j!wu$F]S1kO3S1l!sM$=Q1Mf2!y|%mQ1Mf:f1O2O3!{8%i201rpB1120O2O2i211RpB0121O2f0Q1Kf8f6!zq&!ss'9Q!yR0!yM$nO1S1o!uG&pO2Q1Sg00G=S1qp,!s2%ZS1r!{k'S1sO1S1t!u[&!t$7!w>/!}y&uO1S1v!s2%w!t:&x!t:$p,2MCO1!suA1Q!sh%yO1S1zO1S1{!sk&|!u#'Hlg00IoS1}!tx$2S1~O1S20!t#>1Q1y!ta$21!st%22!st'K:Q!so+23O1S24!soAX!so%5!so&6!so'L=S27!vZ&1S28!slA!v@%29!sl&:!sl$f7!v=@8O1S2;!sX&<!sX$Q!x%%!wS1!{8/nO1S2=O1S2>O1S2?!{B-2@O2S2AO1S2B!tD>YO1S2C!tD&D!tD:!#5f-!s/%YO!}42O1S2EO2O1S2F!xrAOO1S2GO1S2H!tE&I!ucC!tB%n!t@5J!t@%K!wTA1Q17O1S2LO1S2MO1S2N!tH&O!zyL!sc%PO1S2Q!sc&RO2Q!|NC!|E%2S!sY&T!u`&bp,2sp!ua02P!uM,UO2S2VO1S2WO3!t&9XO1S2X!s}&Y!w~=!s%$2>!s~%!#7k'S2[!vX%\O3O2!s$7!tD,:Q1R!z~0!#9q+Q1UQ1V!#81'<Q1^f;Q!#8E0Q1`!so$aQ1bf:!tk$!#86$2]!#86%eQ!#6~3;!#6~22]f9O3Q1hQ!#6R+mQ1Mf>!#6I-!#6D+!#6?&!s>%f0!uE,;Q!#5s$!x#3<Q!#4w?<Q1|O2Q!#463<Q22O2Q!#3]3<Q26O2Q!#3/3<Q!~l':!t26!~V$!}f4<Q!}P$!|g4<Q!|I$!{e4<Q!{?@<Q!zy9<Q!z^$!z21<Q!yt$!y??!si-=!vcA=!vc:=!vc:=!vc:=!vc+;!t26!vc9=!vc:=!vc:=!vcA=!vc:=!vc7=!vcA!sO,>!|z+;!|zB@Q1^f?!|z?>!|z/^!|z=?!|z4^f=O!|z7Bf!sr$_!|}O?!y$A@!y$$S2`!y'$S2a!sD222O2S2b!y1$S2c!sD36O2S2d!y7$S2e!sD3:O2S2fQ1Sf>!tG62<O2S2g!y@$S2h!sD3DO2S2i!yF$S2j!sD3IO2S2k!yL$S2l!sD3OO2S2m!uk/S2n!sK3RO2S2o!yX$S2p!sD3TO2S2q!y^$S2r!sA0YO2S2s!yd$S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!}\8A!}=:A!}=:A!}=:A!w%&{Q1Sf?!w%4A!}@:A!}@:A!}@:A!}@AA!}@:A!}@7A!}@?!sM,B!}>+?!}>BDQ1^fC!}>?B!}>/|!}>=C!}>4|fA!}>8F!#;:RC!x_:D!x_:D!x_:D!#6v'B!wM4D!x\:D!x\:D!x\:D!x\AD!x\:D!x\7D!x\A!se-E!v$:E!v$:E!v$+!tq5E!v$:E!v$:E!v$:E!v$AE!v$:E!v$7E!v$=!sK,F!{\+C!{\BHQ1^fG!{\?F!{\/}!{\=G!{\4}fEO!{\7J!{\SG!xB:H!xB:H!xB+F!w34H!xB:H!xB:H!xB:H!xBAH!xB:H!xB7H!xB?!sc-I!uf:I!uf+G!tW4I!uf:I!uf:I!uf:I!ufAI!uf:I!uf7I!uf;!sI,J!{$+G!{$BLQ1^fK!{$?J!{$/~!{$=K!{$4~fIO!{$7N!{$SK!x$:L!x$+J!vq4L!x$:L!x$:L!x$:L!x$AL!x$:L!x$7L!x$=!sa-M!uL+K!t=4M!uL:M!uL:M!uL:M!uLAM!uL:M!uL7M!uL9!sG,N!zL+K!zLBPQ1^fO!zL?N!zL-30!zL=O!zL330fMO!zL7R!zLSO!wf+M!vW4P!wf:P!wf:P!wf:P!wfAP!wf:P!wf7P!wf;!s_-Q!u-:Q!u-:Q!u-:Q!u-AQ!u-:Q!u-7Q!u-7!sE,R!yl+O!ylBTQ1^fS!yl?R!yl/1!yl=S!yl41fQ!yl8V!ylSS!wH:T!wH:T!wH:T!wHAT!wH:T!wH7T!wH9!s]-U!tl:U!tl:U!tlAU!tl:U!tl7U!tl5!sC,V!y4+S!y4BXQ1^fW!y4?V!y4/2!y4=W!y442fU!y48Z!y4SW!w-:X!w-:X!w-AX!w-:X!w-7X!w-7!s[-Y!tR:Y!tRAY!tR:Y!tR7Y!tR3!sA,Z!xX+W!xXB\Q1^f[!xX?Z!xX/3!xX=[!xX43fY!xX8^!xXS[!vl:\!vlA\!vl:\!vl7\!vl5!sY-]!t8A]!t8:]!t87]!t81!s?,^!w|+[!w|B`Q1^f_!w|?^!w|/4!w|=_!w|44f]!w|8b!w|S_!vRA`!vR:`!vR7`!vR3!sW-a!so:a!so7a!so/!s=,b!wA+_!wABdQ1^fc!wA?b!wA/5!wA=c!wA45fa!wA8f!wASc!v1:d!v17d!v11!sU-e!sU7e!sU,!s;,f!v^+c!v^BhQ1^fg!v^?f!v^/6!v^=g!v^46fe!v^8j!v^Sg!uo7h!uo7i!uo+fO!$0P$M[!#~I$!te$!#`o$!#vj$!#x>$37O1Q!$36+S38!sL$!s7&!sU&37O1S39O1S3:O!$2h$Nn!s}-!t$%FQ!$#]'2S3;g00PCS3<!s<+!#x<2!#y=,3=O1S3>O2S3?O2S3@Q!s^-g00P_S3A!t&,B!tQ$R8!uP4!#~?'2!#yN0!s8-2MO1!s$;S3CQ23O2S3D!sx$qQ23g00SKS3E!t-$!u~$FQ1bQ!t]'!uj-!~h%!$#p7!$#v-!s+$!tTAGO2S3HO2p,3HLbg00Shp,1Fp,1Sp,1pp,3PBLO4!wB/p,1SO2S3I!u/%!$/m%TjO2S3Jg00V2S3KQ2S!xo,39!t;%LO1S3MO2S3NO2O2S3O!s~/g00VOS3Pp,1pO1O2!v6&!s7'!tY&2S3QQ!sf%!$7M$W\Q1BQ3JQ!s`13Q!tv%!sM'X6S3Rp,1F!#~O-Z!sT$2;!|Y%!sF5!xM72=!v\,S!vi+2Q2S!slA1Q!sU03FO3!sR'!uY2!#H,,S3T!#3X=pQ1^fo!#3X>n!#3X-U!#3X<o!#3X3Ufm!#3X7r!#3X@f0Q3OQ3Tp,3Hs!#qv$BQ2Up,2spO2S3VQ1B!$'m$3NO2S3W!z9%tt!|i1!w6%z!w0,XQ!$6c,3Y!sT'q!s=+Q3EQ3Fg00Y?S3Z!|7,!x61!|+-2GO!{t4[!#8U%!#n\'Q!sq,!yk$!s4&Q1IO2S3\!wi%]O2g00ZR!#3&0FQ1~O2S3^Q3<Q1~Q!{z,:!u;%_O2S3`!sb$[f!sb02NQ!#42-a!tI$A!#51,HO1S3bO2S3c!v^%mc!}U-2MCO2S3dQ3<!s3$!ss0e!t?$]<Q1bfu!y4/f!y4$g00]^S3g!xb$@Q!s<%3Q1a!s1&!vp$!yq$v!sc,!yn&`Q!s^+1bfw!sF1!#;`>|Q1^f{!{-8f!zn9{!zn31bfz!t?,fy!zz8~!zzB1!u4,x!u42S3hg00^AS3ig00^bS3jg00_jS3kQ1Vfzg00a0S3lf{g00b4S3m!$Gr$bQS3nQ1@!~k$!s0$Q1s!s/&2V!s/&!xJ+!s5$fx!s-%!x&&!sZ%bp,1K!wu/o!sS&y!ss'7!sj/Q1F!s/<23!s8'~!sSE!s\,A!s8+g00c1S3pQ1@O1O3!s$9S3q!s93g00cQS3r!s0$dXS3sp,1tg00ef!t#$!}%&!w5%tQ!s%-O6S3ug00g9S3vO4S3wO3S3xg00h=S3yg00iES3zg00ieS3{g00jW!sv$;O1S3|g00k_S3}g00lgS3~g00moS40Q!s%~!s%9g00nNS4!#3u$42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4Xg00nmS4Yg0105S4Z!#Co%O2S4[O2S4\Q4YQ1FO1O4S4]Q3pQ3jO1g010SS4^!xa$qfyQ!s_'2S4_!s;$LQ1@f0!xv%4`i221z!}Y$2g0111Q2SQ3MO2Q3<Q1FQ2S!#>h%F!s</3N!#F[&!s+%!sH&2SO2S4ag011YS4bg0125!sv%f1O3pB0000i232Ha!t?$3Q4aQ4b!t,'!sz/123Q1Qi246__sat1pB2124i25!s6%2!s6$5S4cQ4bp-0Q1@Q3pg012YS4d!u{$3ES4eQ!s3'eS4fQ1@f!u}$gg014CS4h!|p$g014aS4ig015ES4j!s;'60S4kg016OS4lQ4lg016oS4mg017OS4nQ!sQ&Q4kQ!sG$Q!sB$83S4oQ1@g018^S4p!s1%9AS4q!wD$3O2S4rg019dS4s!}O-O2S4tO3S4ug01:GS4vQ!sF&FO2S4wO4g01:nS4xO7S4yg01;NS4zQ4lO1Q4i!t]:<0S4{!sB7Q!u89Q!u3$Q4tg01<TS4|Q4rO4Q!tC%}g01=;S4~!s`7f3O6S50O7S51Q!tf+!t3>g01=_S52!t>$r!uc&!zl+O3S53Q4vQ4w!tN'54O8O8g01>B!s|,mO2S55g01>df0f2g01?VS56Q1`Q3zO2S57!{X$`g01@0f0f2O2Q3zO3dg01@\!v~%f1O3O4S58i264__ff!yu$6i278__varmap!s8$7i285__wit!s5$8i294__x1!{4$9i2:4__p!s4%:!zT&!#;8'0!#;8259Q1AQ1Df2O2S5:!sP'qf2!}i-5;!sS&<!|}/!|/$9!s+$:f0Q1Bf{!#O`,f{f2fyO4S5=i2;7__arith!u$$;i2<;liafast_de!uL%<g01A;Q4_!#Az%3|O2S5>O2S5?g01A[S5@Q4_Q5>Q!|~1!|l$Q!|t&Q4gQ!|`&!zL:Q4yQ!znAQ!yP/!ztWwQ4|Q53!yG&!sSA53g01B>S5Ag01BeS5B!si$!zD$2SO2S5CQ1<O!ss'O7S5DO8O8Q55Q58!y8%!y+%!x{%!xs%!xk059Q5:!#F/+5;!#6?$5;Q5>!#AP$!xB9Q5=!wu%!wf%O3O6!y5&5?!x~&Ee!s8%g01CHS5FQ3wQ4\O2Q!s1&!#8h%!|U$GeQ!#A}%!sA$]O4eg01DLQ3jQ3xO2S5HO6g01DmS5I!sN+3nQ3jQ!#9O+O3S5JO4S5KeQ5Kg01F4S5!sj%!t'${Q3lf|Q3m!y3$n!#BsQ!#BF%!#Bs-!#Bb'zQ!#@{4Q3rO3Q3uQ3vO4S5MO3S5NQ5Jf0O4Q!u<%{Q5MQ!u%%OeQ5Og01GBS5P!#YZ+}Q1pO2S5Q!#]g4}Q1!v8$R!#bE-S5S!sK3!|:$T!$D7$5U!sD22!~9$V!$D7$5W!sD36O2S5X!$D7$5Y!sD3:O2S5ZQ1Sf{!tJ%[!sH3<O2S5\!$D:$5]!sD3DO2S5^!$D:$5_!sD3IO2S5`!$D:$5a!sD3OO2S5b!uq1c!sK3RO2S5d!vY$S5e!sD3TO2S5fQ2WO3S5g!sD3YO2S5hQ2\O3S5i!vs3!t$$jQ1Sfz!tJ%kQ4bO2S5lO2S5mO2S5nO2S5oO2S5!x0$qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wO2fqQ5PQ5SQ5wfm!s1$UQ5vfi!s1$WQ5ufe!s1$YQ5tfa!s1$[Q5sf]!s1$]Q5rfY!s1$_Q5qfU!s1$aQ5pfQ!s1$cQ5ofM!s1$eQ5nfI!s1$gQ5mfE!s1$iQ5lfD!s1$kQ4bfCQ1QO4!s$=!v1,5QQ1S!~5$lf}!|m[z!|m>{!|mExQ3~Q4QO1S5yO2O1S5z!|>/!|4$Q5FQ!sO&UO1S5{!sO%|!sO0T!sO1!#I94WO1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O2!#lb05V!s|0!sQ%5!sL4X!sL0!t3$66!sL4Z!sL,4X!sD4\!u6?!tm%7O1S68O1S69O1S6:O1S6;O1S6<!st4^!st-}!sw$PO1S6=Q4YQ2EO1O2S6>!s\4`!s\0!sT&J!sT%?!sT4bQ!wI2dQ!x'2f!uJ1RO1S6@!sn4h!tD7[!tD%A!sT4j!sz1TO1S6B!sL&4b!#_g+!s$5S6CeQ6Ceg01G]Q5xf}Q3ng01HeS6D!#;7$IES6EO2S6Fg01JMS6GQ1@Q6EQ1oQ5yO4Q3nQ6FQ!s=,wQ5{!s=6{Q64!s=521Q65!s=65Q66!s=69Q4X!s=6;Q6<!s=6CQ6>!s=6HQ6?!s=6N!u-82Q!u\82SQ6@!s=6XQ6A!us6PQ6BO4Q3pQ6F!#Ve<O3O3S6HO3S6IeS6JQ6IQ5PQ1AQ3IQ3<!$ir=!s%~!s%a;O1O1S6K!#b}36L!s93!s$qS6MO1S6NO2S6OO2S6!vf$1!#cU'sO2S6QQ3<Q1sQ!sM%RO2S6S!sM02VO2S6TQ3<Q2V!sM&UO2S6V!sM0!#br,6WQ3<!#8_,>O2S6XO2S6Y!sY/f{O2S6ZQ3<f{!xB&3=!u-%[O2S6\O2S6!#?L$AQ!#d+,!sD%^O2S6_!tQ1oO2S6`!tK$o!sM&aO2S6b!tE0|O2S6cQ3<f|!tE$9O1S6dO2S6eO2S6f!t=$@!vI1FO2S6g!#W3%!t$%hO2S6!#?0$AQ!sB+!u>%6M!u>%jO2S6kO2S6l!sL$l!s|023O2S6m!vx$3!vx&nO2S6o!uk'!#h:&!sB%pO2S6q!t@9!s%%!$nz,6rO2S6!xQ$t!sY3!su%uO2S6v!s?$!u=4!v-%wO2S6x!u&1AO2S6y!u&$A!so&zO2S6{!tf66LO1S6!w6$}O2S6~!#B4$70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BQ5PQ3IQ6O!#PIb!#Ot[!#We+7CQ50O7S7D!#Ps'7C!#O6HS7E!#T~&!zu'0O!%%S$7FQ1G!#O%4S7Gf!#^U$!#uE:!${?-O1S7HO2!#qk$7Ip,1Sf?O3S7J!#On-!vby50!#S-A!#Z?07HO2O3Q4|Q!#S7$5CQ10Q3LO1O3S7K!w3+LO7S7M!#[OGQ4rQ5A!t-&!{&$7N!sn+O!#SxO1Af1!w<%f0Q!vq+O2S7PQ3<f1!t,&Q!#Y>73!w?-R!#T//4S7SQ5PQ6SQ7A!s/$QQ6R!wV+!tK'@Q3nQ4dg01JmS7Tg01KYS7U!#@D$LBS7V!ud$!t^$WQ!s?$Q!s:&0Q41O!yf$X!s9'!s4$YO3S7ZO3g01LkS7[O2!xh'O3S7\Q!#cj+MWS7]!s_$fQ1@f!t3$^f1g01N5S7_!wB$O4!|wx!x#$3XO2!}#$!#cn$!%#-%2S7`!x:+aQ!#aq94O6S7bO7!#[fB!tl:7C!t#;5O6S7c!t#/!#\-E!{W'7`O3S7d!u5+e!#[EDi2=4__x!#uJ$=!zY%i2>4__p!s:%>!yE0!#3T$3Xf1O2f!$95&Gf4!#k:'1qf2f3O2S7f!#[u;=!{#%!s+$>f0Q7IQ3]!#}O'!{9$<f?O6!#3Q7!t]1!{#&Q7T!z\1!tP$gQ!{1'NSS7h!s1%O<!s\$FO2S7iQ7WO3S7jQ7ZO3O3Q!zm1!#4Y'!ze%!zk/!t-$kf2Q!zf+f1Q!zrc7c!{4X!xm%7`g01OeS7lQ!{H,!u\$m!{H'7O2S7n!u_$4|!sI'[O2!yF+o!|\YtQ4|Q7n!sm+p!{C;6O6S7qO7O7!|H\!t$:7O6S7rQ7L!|HK7dQ5AQ!#7],s!#dYI=i2?4__x3!s4$?!#7s%!|8$i2@4__p!s@%@!zj61Af3!#=#&qf!$,y%f!$6|$!$,B4!#5h$tf4!#Pv$Q1Af6!sa+!#8y,Q3<Q7fQ6N!}#B?!},/!s+$@f0Q3IQ3\Q3Y!$-J,!}?38!#9Q0Q5PQ6VQ7@!s/$TQ6U!#Ab~!#Ab:!#im$UO2S7u!#Am/Q50!#6=P4pQ!#6=%uO3S7v!#j^&!#=]PQ1BQ2U!#BD&!#5d&bf1!ts&w!#x{/!#=Z,Wp,2sp!$56$O3!#5J7Q!#Au~!#Au24r!~,$!#AO&!|_Lv!|_0!#A;Vf0!{8/w!{81!vR0V!vR<O4S7x!zW$YQ7?!s/$WQ6X!z`~!z`BN!#?K%!z]9!#IFJ!y}1N!y},G!v?9c!#SE'f:!yk~!ykR!#9i%bO2S7y!yvR!#HA-3>!#:S,z!z%[b!z%&f!#Va%7{!vj9a!vj<O4S7|!yz$]Q7>!s/$ZQ6\!w%%Q7EQ!#Mj%f}Q1IO2f}f{!wS~!wSX1I!vi+O7S7}!#LnU[O2S7~!wV'80!wVZ!%ZH$S81!#Lf%[!~[:!#R+$}!vm7O4S82!wM$_Q7=Q5PQ3dQ6^!wV23ep,2MC!$@u$!sg1S83!#M:5!#K|+!#D8&!#Co$f!s632Q7^O4!#D-\b!w<Hq!yC$7O2S84!w<+5!#KR\c!tDA84Q4|Q!}f+S86!t9-80!#AmJ!#A_-!#Jq1f!}<$0f!$H-%Af4Q1Bf2!}X-2!x}1!#Jm@3aQ3d!}j+!xZ$f9f:!#Jn0!#@U%bQ7<!s/$`Q6a!}Db!$2dI!#?\&u!#?N\!#DO&!#Zq&87!#?V-!$6]+88!|R<!$D,$IO2p,1Kp,2HK!#4Ho!#3OKuQ5AQ!#3D'!v&P81Q3<Q88!#31@!v'%p,1K!ub<O4S89!xt$fQ7;!s/$cQ6e!x}m!#=|Q87!#=n:1Bf~!$^1-8:f~f|!#4r2;!#5G%1!$4bb!#8QKd!#<~+8<!ubCQ!$3/$!#84$d!x%1f0f~f5O2!we1Q5PQ3@Q7:!s/$;Q3?!#7L2!#<&k7DQ!#Zv/!x%L!#5/2AQ7F!#Xp$!x96!#4Z+BQ3?!$N&'fDO4!up/!u\|!#>w<7zO7!ux2z!ux\1Af1Q3<f0!#C8$!#[x$!#BE6!v-0;!v-<O4S8=!}V$iQ7!}h%gQ6hg01PH!tA$Bg01Q6!s1,kO3Q1FO4S8>Q56g01RPg01S6O2S8?O4S8!#Qz$lQ78!st'kQ8>Q!sC%A!sC'7Q!s2&oQ76!s/$mQ6n!#Jr~!#Jr?3C!#Jrt3C!#JrCHQ23fC!#3s2B!#Ag51!#_}4!#gd'h!s+$iQ7XO3Q7Y!#_]J!s+&^f3!#_Y,3!#_e0!sO/!#Bp%3Q7k!sO1O!#`+^!wb?!#e\+l!tP$m!#VW&!#_c$8O2S8C!s4'yO2S8D!$$=$!#M0,G!#6F,E!#CX\q!#CXADQ5AQ8C!t9+F!yT/O!#CXO?!~[:!#^-,!#oC%3EQ3!#@0$!#^0$O2!uf%2Q1Af5Q3<f3!#^I&<f2!#]eQf0Q3@Q3D!$]M,!$oL'3fCfDO7!#3O0!}|$qQ75Q5PQ3^Q6p!#JD2`Q1~f;!#Nn~!#NnM5A!#tl/1:O1!$Hw,!x'0!#N;R!#7F$_!w@$!#sn:^!v&6!vb&tQ74!#6:&s!#6:&!s7$vQ73!s@'u!s@0iQ72Q!#6z%xQ71!sL'w!sL0{Q70!s/$yQ6z!#EfbD!#HjN!#y812@O2O3S8G!#E|V7F!#p$+1!sq$S8H!#F-6Q!#|&o!#zhJ8G!#`E\7PQ3<Q8H!#`79Q!#z22!x;$~Q4b!x^'}!x^+!$DJ2S8IO!$DY@!$$e%g01S\S8JQ3lf~!$D[Z{Q!$D[<|!$D[C8KQ4PO2S8L!#c@$8L!v/$!#l=%!$-w&8JQ8KQ4QO2S8!$b6%8M!sO>RO2S8N!sO&N!sO>SO2S8O!sO&O!#BH%!sO7TO2S8P!sO&PQ6[!sO;UO2S8Q!sO&Q!sO>VO2S8R!sO&R!sO>WO2S8S!sO&S!#JN$!sO75}O2S8T!sO&T!uC=5~O2S8U!sO&U!tI=60O2S8V!sO&VQ6j!sO;1O2S8W!sO&W!sO>2O2S8X!sO&X!w`=63O2S8Y!sO&Y!sO>7O2S8Z!sO&ZQ6r!sO;8O2S8[!sO&[!sx>9O2S8\!sO&\!v=>:O2S8]!sO&]!w`=6;O2S8^!sO&^!zN>0Q6;O1S8_O2S8`!sW&`Q6|!sW$!$G2@!s$/S8aeQ8aeg01T`Q8KQ3nQ6Dg01UiS8bQ1@O2S8cQ6GQ!s4$Q4PQ6NO4S8dQ3nQ!s@0Q!s@&e!s@4R!s@&f!s@4SQ3>O4S8g!s@4TQ6[O4S8h!s@4U!s@&i!s@4V!s@&j!s@4WQ6dO4S8k!s@35}!tP&l!s@4~!st&m!s@360Q6jO4S8n!s@41!s@&o!s@42!uz&p!s@43!s@&q!s@47Q6rO4S8r!s@48!sZ&s!s@49!u+&t!s@4:!uz&u!s@4;!st&v!s@38_Q6|O4S8wQ3pQ8cO1S8xO3!s$IS8yO2S8zeQ8zQ5PQ!#_?+FQ!$y;$Q!$x~0Q41f0O8S8{!{6&{!{6&S8|i2A1xpB112!{r%!srE!$5Q$!sw%}!sw&}!sw+~!sr%S90!suJ2!sp$91!sp%91!#jh&92!sp'3!spJ3!sp%4!sp&4Q1CQ6KO1S95!sx%6!sx'7!sxJ4!sx%8!sx&8!u\'99!sp':!spJ5!sp%!$gx%9;!#4Y%!sm'<!smJ6!sm%=!sm&=!t_+>!sp'?!$DS$9@O2S9AO2S9BO2S9CO2S9DO2!$2d$VHS9EQ3tf0O2S9FQ8|epB012AQ5PQ90Q9DQ1@Q9FQ8~!s?/3Q9C!sg%W`!sd&Q92!sH/7Q9B!sH%Xg!sH+6!sH/:Q9A!t'&99!s?/<Q9!&MG$1Z?!ur6f0O7!sT-?!#aX%9Eg01[!%A`%!t=%>!s|'!#Bt2!w&2g01\nS9GQ3lp+01A!#B]Z}Q!#B]<~!#B]C9H!}T%3S9I!xD&I!xD&!}L99GQ9H!}<-3S9J!s_&J!s_G2!sZ%K!sZ&!#je$!sZB3!sZ%!#DP%9LQ!|`%!sZ@4!sZ%!#D[%9M!tjG5!sZ%!#Df%9N!|40!sZ:6!sZ%!#Dq%9O!t61!#=G2S9PeQ9Peg01^3!xh&@!xh[|!xh>}!xhCQ!#<921Q6|!s=6!xW%!sB92Q1I!s=63Q95!s=64!sk95Q6d!s=66!sT%!#:532S9QeS9RQ9QQ1Qg01_<Q1V!vf%9HQ3p!#@u$`ES9SQ1`O2O1S9TO4S9UeS9VQ9Ug01aKS9!%:8$Q1Vg01bWS9XQ4:!v[$`Q3zQ3pQ1`O1O3S9Y!s3$?Q6EO1O1S9ZQ6HQ8yQ9Tp+01B!w~U~!w~=!x~&!x%4S9[Q3r!x&%Q1]Q1^!#3:$1_g01coS9!%1T$dO1S9]Q3nQ6EQ3~!x%%!s4,!$JT%!s9'6@!sB-3!sP04!s405!s406!s407!su,<!s=-9!s=,A!s/'B!sF-<!sk0=!s40>!s40?!s40@!s40A!s4+5y!s/'{!t='>!s/'6!s/'?!sS<4[!sJ'4!s/'5!t6-L!tD0M!s40N!s40OO1!zB$E!$dS@!s$GS9^!%3l$e8S9_O1Q40Q8_O1S9`Q!|<%!#H{'!#Hj'!#HY'!#HH'!#H7'!#G~'!#Gm'!#G\'!#GK'!#G:'!#G%'!#Fp'!#F_'!#FN'!#F='!#F+'!#Es'!#Eb'!#EQ'8w!s/&!#3w/j!#3w=!sB72!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=%!#M]L!s$cS9aQ3pQ9S!#3x%DQ9SQ9S!#;7$b!sA2!s%&EQ1@O2Q8bO2Q6!&\y$9cO9S9dQ5JQ56!#<&$f>S9eQ4e!%1>$2S9fQ6GQ!s9,Q!sU$O4S9gO2Q1LQ9fg01gGS9hQ1VQ!#<8%zQ9YQ9Zg01hHQ1]!#;{$g01iTQ1@Q9[O2Q9TO5S9iQ!%2Q&8Q9gO3dQ57g01j4S9jQ16f0O1Q16f1!%SW%LQ16f2O1f1f0O!%cH$@g01jRS9k!#ok$Q!s/$!%4<$9l!#e1$!sN%Q9k!&h3$!s/%0O2!sh&6f3O1!sA$!%P^%S9mQ9!%P~$6f4O1!&nx$!sB%g01k<f2!tO%f0n20!%R,&12!s-%0i2B2b!$Za$Bi2C2b!%==$Ci2D1n!s1$DS9nQ!uW49mpB112B!s+$C!s+$DS9of0Q1<Q1^Q1SQ1]O1S9pQ5!#}@$]!wI%!uR$!sK%!uT$Q1<Q9pO2O3dO4i2E1HpB212ES9qf4f3!u4&L!%Tu-g01k`S9r!#Em%C!#EmY!#@Q%!#@p>A!#K]Dsg01leS9tQ9dO1S9uf!&Hg&!&mm%Q!&mh$1miS9vg01o1Q6Hg0209O2S9wQ9uO2O2Q1kO3S9x!%#O%1mQ1Mp+01E!y5'y!#k@,0!u{$21<S9z!#E&%BQ9sQ9dO4!%X20!v>%!#Bc$BQ1_O5S9{!%X;-SQ5FQ9sg022@S9|!u;&}O2O1g023BS9~Q9s!se$g024IS:0!sJ%:1O3!%X\%!#JP$!yC$1O2!%Yg/!wk+D!wk^A!wkAB!wkD:2Q!w^0!w,5!&ND%S:3!w,2Q!w$+CQ:2!w$:D!w$&!&O\$S:4!w$4:2Q!vs%Q9~Q:2!sv&!va9!%]H<!y#$!t:&D!t:&!%]Q/e!s@,!uc&!%];$!tk&!$>0&!vT$O!%]A5p+01G!%]D6S:6O!%eC-!xL2F!xL^C!xLAD!xLE7!xLCH!xL'8!xL<EQ:7!xL:F!w8&E!w8&9!xL57!xL/7!sv&!xL3!vP0G!vP^D!vPAE!vPE:Q9uf1!vP6M!#:-$!vV&I!vV';!vV<FQ::!vV:G!vV&F!vV&<!vV+1!vV':!vV/:!sv&!vV1!{tAI!t2&H!t2&=!{t4H!{t9G!{t1F!{t;K!{t9>!{t0!xD+I!xD^F!xDAG!xDE?Q9uf3!xD86!xD-L!xD'@!xD<I!uF&J!uF^G!uFAH!uFEA!yo:J!xc&I!xc&B!xc+4!yo'A!yo/A!sS%!yo4!vD47!vD-M!vD'C!vD<J!vD&K!vD^H!vDAI!vDED!vD:K!vD&J!vD&E!vD+5!vD'D!vD/D!sS%!vD0!}3AM!t0&L!t0&F!}34L!}39K!}31J!}3;Of1O2S:G!}65H!#:+0!x519!x5$:GO3S:I!x+<M!x+&N!x+^K!x+AL!x+EJ!x+:N!vz&M!vz&K!vz+8!x+'J!x+/J!sS%!x+2!ue-N!ue&O!ue^L!ueAM!ueEL!ue:O!ue&N!ue&M!ue+9!ue'L!ue/L!sS%!ue-!ziAQ!t-&P!t-&N!zi4P!zi9O!zi1N!zi;S!#8v8O!#8v0!wS'P!wS&Q!wS^N!wSAO!wSEP!wS:R!vK&Q!vK&Q!vK+<!wS&!u4%R!u4^O!u4AP!u4ER!x~/R!t~%!x~0!uM3S!uM&R!uM&S!uM+=Q1S!#hb$:T!sH,O3S:Uf0!#u{&!su$!s[3!v&+S!v&^P!v&AQ!v&EVQ9]!v&+V!wb&pQ9_O1O3S:W!v2<T!v2&!&Uj$S:X!uU+>Q!v&%!&V+&!{@%ef0O1Q:UQ9nQ!#UD'eQ:T!#U<&d!#U<2e!#U<':T!#U<%!#U7$!|P'!'B|$dQ1Qg025LS:Y!s7%O2dO3Q:TO3Q4^Q1=Q:T!sV$!u93V!u9&U!u9&Z!u9+@f0!s?,O3i2F1b!x<$FS:[f1Q1ef0O6!sx5U!sx&T!sx&\!sx+?!#33%!s@%O3g025oS:]!#4$=W!ss&V!ss&^!#4$3V!#4$8U!$ex,:_!tD$!#4':Y!#4'8`!#4'&f@Q5P!{$'!v>-!tO&U!tO1@!tO&T!tO/a!xz$O3S:b!tR02_!tR&X!tR5S:cO2S:df0Q5PQ:bQ:c!tV$!%c[,@!%h8$:e!%d]$:f!sD3xO2S:g!%eH/:hQ1AQ!',4$!'+t$!'+\-2fQ1SQ:a!sQ%iQ2zO2S:jO2S:kO2S:lO2S:mO2S:nO2!t90RO2S:oQ1S!ua%1O3!u,$fQ:n!z@&!u`%V!'9'%=!sd%f0!u2$!yo'pp!#A}$ef8Q1!#^;$`Q1iQ1p!~0$hQ2:Q3pQ1h!to%q!#|_%6!t:$hQ:m!t:3x!t:2!v$,!tA'rp!#MO$gf8Q1x!tA-xQ!t-12aQ:l!t-3|!t-120!t#'p+01BQ2`f8Q1|!s|-|!s|3cQ:k!s|2!'HC$!s|-4!s|'f}Q2bf8Q22!sy,22!sy3eQ:j!sy36!sy28!sy+yQ2df8Q26!sy-6!sy2!xy$g026I!y<,!#7d'V!#7d]S!#7d@T!#7dBg026gQ9^Q2:!t|$1Q!'CD$!sb$!%~5+1S:s!'>o$1!u\$=Q:s!uR$!{]+:s!#6%'!sh+U!sh1t!y`1!~G&!&aQ,!ym,!t3&1SQ:_O1S:u!|<+:tQ:uO3eQ2{f0O6i2G1ApB212G!x%$hQ2y!x%3<!x%2B!x%+qQ2gf8Q2<!x%-<!x|3jQ2x!sy3D!sy2F!sy+mQ2if8Q2D!sy-D!sy3lQ2w!sy3I!sy2K!sy+iQ2kf8Q2I!sy-I!sy3nQ2v!sy3OO2Q:rfeQ2mf8Q2O!sf-O!sf3pQ2u!sf3RO2Q:pfaQ2of8Q2R!sf-R!sf3rQ2t!sf3T!uI2W!uI+]Q2qf8Q2T!sy-T!sy/!sp2Y!sp2\!sp+\Q2sf8Q2Y!sp-Y!sp-O!$TN:!#471R!#5?3+01T!zP,f[Q:of8Q1!u|-1!u|/O4Q:be!#:=$f:f1g027kf1Q:qQ1jQ57f0O5O2i2H2Hr!sy$H!s+$0O4S:vO4O4i2I3Hms!{3$I!#@4$i2J4__rc!s4$J!sV$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#ps%!sF$Ei2L3Hf!t?%L!sSEM2H!'[8$M!sRC!s+$1!sL'0!sL-12A000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc0!s4$Si2T3Hs!v$%Ti2U2C!&:~$Uf0O1g0296S:wQ3hO1Q3i!&%z$Q3yQ1kQ3{Q!&<D/:x!#vH&!xr$@Q!&<0$:wQ4`O!#t/$2!$]o`g029OS:y!$]i8yO6S:z!$jUB!$}0,!so:54O6!&-ySg02:3S:!$u5%S:|Q5:Q5<Q:!$uG+!s+/!$^f+!&-{0Q5?Q!&3F7!#:e$!$pd/gQ7Z!$pNI!%3i+!$pX&!%Q3,!%Q50S:}!$b=B!w'E!%4RZ!$p-$XO2S:~!$p$,:!%9]-;0!tLZ4}!%:xF:!%:'';1!$j{,!&4|$!%4\O!x#+:|!$os&f2!uC%2S;2Q1AQ7t!s;$f3O2S;!&fu&BQ!$gW$3!&:x,;!$NU%;4!&5c8!yl1!%5'%f0Q38!%+`'f{f2fBfy!%4y13O6Q:wQ5EO1e!s/$GO1!&5X/:xO4eQ5HO6Q!&5F3!~Q,O3S;5O4S;6eQ;6Q!&5A$5NQ;5!&3j2!sM%7eQ;7Q!%va'6PQ7BQ!%bUB!$y[?g!$yd,YO3S;8!|'4S;9!|-Ik!$y'-S;:!%Z@P!#4O:!z;@p!y@$~Q4tO!&CO0O6S;;!}#[aQ!%aF0!sdQCQ7q!%Yc\!ue@t!|z2<Q7r!$tz-e!|}%!$z'[B!%Y<:!&E8&2!#GE+!&[X$!#7b';=!}=&3Xf2O2!%b~$!}N&!s7$6!s7,!%<:%5O2S;>f8O2S;?!}x,4!s?%@!}e:!}k7!%Y^88:!%cn$f~!%YW05f<f?f|O:!#9:/!|@1!uu1!|F5!%cz$4O2!%''3gO3Q;8O3!#9[Ik!|N+!%cm$4O2S;Af4!#9`:!|UC!{\]q!s@<!%c';7p!z?$!%b;t8O6S;B!%b;1!t#P;<!t&;9O!%Gu-!%bd$!|BQi2V4__x4!s4$V!|P5i2W4__p!sF%W!yj<!|d+3!|d;!%'n$!|D&qf2!%cE%!#wZ$!%cE53!|v%!sE$1Af8!s^+!%cB-!sY16O2f:!#;m%@!%+q6!}+CV!}25!s+$W!}8%!%cs&f~!%cu9!}D'<!#<O/!%cy,!%\K-!%UR-!%Q-7!%P\0!w80!#:e4!%Pb1;:f3!%P]I!#:K\!#C4$2LO2S;C!#:V6!}u[cQ!%QH^qQ!%Ps/!#:Ss;!%5Q&!#:P0!%R'$!#:Pu;=!%R4$3<!%5S&!%l;&f3!%RD&;?Q3<f4!%RG6!#9aU3aQ3df~!#^T'p,2MCf5f9f:!#9b2!%Rh-!%Lu7!%Jn&!uL0!%Xb,!#K4f!#J0[7cQ!#I[/8<!#I[SB!%:Y3:|Q;!wi$5Q;3O2Q3<f3!%Kq0!#I%=!wS%f!%Q4-f~O2!#I>/~f5fEf|!%:36!%LV$!%Fe-!%E{-!%EjC!%Bn0!#>wB!#H?'j!%BiV!#>U,f4!#?%+!#>l3!#Hu54Q;A!s\%!%BvL!#?3^!%B+^rQ!%AW/!#>8S;B!%B=3!#3jUV!#3pG!#3s'5!#<\%1!%BV+2!%y@'!%BV+7Q3<f5f!$66';>f9!{W%4!#<mi!#4>%!%B{/!#4G,Q23f5fCfDf|O;!{t2!%8R?!%,4%Q!$~D%!$kU$9VQ9UQ!$jw+Q!$jr-1kQ!$jr+;DQ!$je3!$iX;Q!$iS%fO1S;EQ9^!#}Z&Q9`Q!$XS,!$XC,9cO9S;FQ;5Q56Q!$Wf3!s@$O4S;GO!$Wf%Q!$Wa1!to%!$WA/;G!$WA$Q!$SH<Q9rQ9sQ9tQ;FO1S;H!$Qk7Q9vQ9wQ;HO!$QW';IQ!$Q@3Q!$Q;0;F!$,j'!$Py7Q9|!tD&J!$%%&!$Po%Q:0!s@&KO!$PjH:2Q!u20;IQ!$O$B!tm-!$Nf8!te,!$Nf&!t]:!$3x5!$NL0gp!$NL-!$MX::7!u:5!$KnA!u:/!$KT7!u:-!$KT%!u:4!tL':Q;H!$J%,;IQ!$IdB!tL/!$IJ7!tL-!$IJ%!tL2!vX7=!vX4!$I0'!$H<4:?Q;H!$Fi,;IQ!$FL?:A!u+0!$D_7!u+-!$D_%!u+4!t:+!$DB>:D!t:0!$BU7!t:-!$BU%!t:0!v>7F!v>4!$B;'!$AD4;IQ!$A0?:J!tr0!$?C7!tr-!$?C%!tr2!$?C/:L!sx0!$=V7!sx-!$=V%!sx-!uj7N!uj4!$=<'!$<H<:P!tX0!$:[4:R!tX/!$90%!tX0!s`%!$8n2fO1S;!u/$!$8n';M!$8nD:VQ;E!t=$!$7-2!$6l/!t$%!$6l6;M!$6l/gQ;LQ!$6l%fO!$6l1g!$6l';L!$6l=fQ1QQ!$6g%f!$6g$;L!$#d';LQ!$5v$g!$5v,!$5\0!wS$!$5\&Q!$5W4!$5=0!sT$!$5='!$4FF!sX$!$4F':df0Q!#x1$!uD$!#x&%!s+$!#wz%!s+$K!#vqGL!sLH!#wec!tl$N!s+$O!s+$P!s+$Q!s+$!%RQ$S!s+$T!sp$Uf0O1n10212F12001021112N1112D!sN$F!s+$0i2X4Hmc'!s4$Xi2Y2H!#xt$Yi2Z4Hst!'$L$Zi2[4Htt!sN%[i2\4Hsp!s4%\i2]2_!#|+$]i2^3HS'!s3$^!uE7!uk'!#|=$_4Hex!t1%_i2`5Hbas!tN%`i2a3Hml!s3$ai2b3P1!#x[$bi2c3P1!vW%ci2d2P!xp%d!t>?!#|>$e3P1!#Fk$e!sSEf3P1!#G:$f!sSEg3P2!tU%g!#}mDh3P2!s3%h!sSEi2P!u%%i!sREj3P25!s3$j!u%Ek3P2!vq%k!sSEl3P2!%=a$l!sSEm3P26!s3$m!sSEn3P2!#a_$n!sSEo3P2!$+0$o!sSC!sF+0!ss;p2Hh!s2$pi2q5Hbits!s5$qi2r1!s@%ri2s4!s?+si2t1m!s1$ti2u4reg!s?%uo").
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
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | split; [exact RSL | nf; frame_cells]]]]]].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi].
    + run 30%nat [false; false; false] [RVal (EApp1 1 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EApp1 0 (EApp1 2 (EAdd (EVar 36) (ELit (-1))))); RVal (EVar 42)] I3P
          [S; T; SP; E; h; MC; K - 1; bits; BASE; 0; OL; 0; EXP t; STP t; 0; 0; 0; 0; S + 2976; n] FC DL HP DP BC.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [unfold I3REGS, H2B; regsG HR Hfr | fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | split; [exact RSL | nf; frame_cells]]]]]].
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
