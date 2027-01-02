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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_1p () := KReplay.lz_vm "#$wXC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tMD!ub>1Z!u[/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!t0Z<BuildTreeLib7dsc_off!srg9BRT_startC:!stU4D17b2DP5DPImg5psegs!tdZ7BitsLib2BR!tXW8ZlibSpec6zmodel>!u[+Model6bt_upd!t$g<DeflateState7tree_fc!t#zdl!t#uds_heap!t#t;!t#&_len!t'}max!t't8ds_depth!u,xbl_count!t't:ds_opt!w6x=ds_static!t,x8max_code!#3{[3D6P:TreesApi6p:call_frame!#4-Y8DSLayout=p_pending_buf!#;473and00!#86;2le!#8R<pow!tpZ6MemRel;sub_franges!t5=sub!t5a6mapped!#>+8or00!w-c8dsl_SIZE!#?79x!#?Q39Datatypes6option00I!#?YU6CatSim6msteps!#@Ebmkst!{+`6Segs6p7s6p_romC<!sr^=!#;<'6_1p3FXG4Walk2CI!s}xX0!s}w6L1REGS!#Co?!#D5@3!tew3FRM!zO<4bool!{z\9!#Dn$Tac6reg_inK!t6<list!#Fe3!sF31K!tvA!#GM83and01!#78eRod6pAtrees_rod_clear6p!#4>`9!s7$_out!{1xGB!tma>!tm+_refl!#G'a3BRH!sib6BR!vK$!#7La;dsl_scalars!src:dsl_arrays!#?8f9!#IT'9tree_len!tqd9dsl_pendAC!|18notK!#:3B2!#NVkcells!zVa5!sj%!w5p4toff!u}<3na!#4P>!sE$1!t_q5tsize!szg6ZIface7arr_getI!#9\>0!w`a4cell!yAg8BRT_descI!#Q;xid00!wvq:toff_!w{%!#F@;mu!v<[8!#9|&3SDA!#:nj3R6pK!w#|1!#=$72eq01!tC}2!t%}3!#6=78eq_ind_r!xGc;sdesc_!#52[!xO79trod_ok!#@7[!z5-TP!sjdEXP!#U+tsd_extra_base!#U+tsd_elems!u/xmax_length!#D/v;!u/$_range!t-xtsize!v=&!t-w!#g:%_val!t-w9SDA!v<}9STP!t+&!#YK<t!|bc@!#Wy$_rod_apart!t;<>pow_pos_nonneg!#WH7!#ml$!#[L<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uG$!#XB=!#OA$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ts=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#V;A1!sxA=!sx0C!zN<4find!vDE!vgF7!~vc5tr_lo!slghi!slc8tr_sdesc!unE4C3!#zo$7tactics<f_equal_help!zfI!#EN,5Lists7ListDef6Forall02I!#LSY!#]i$8sidecond!#MD\!so'c_deno!#8SZ!#_I+3mkEC!#QT;app!t0d6NoVal!#=}w3stF!uxeF0'K!xEj3!soa6region01!smZ!$&X,4e!#36$!soj2!v@k5!sok1K!$2t?5Instr;branch_!sX$4!v'k!#:&6!#@P:2!#4$C5Psatz06!sOK2!tLN!tx7!#A8+3!#<BE6!#CX;7add_0!#Qt[!$2D-ed!#s|_3rdn!#bfC1!$9<:?!s<26BvBase=bytes_le_to_Z!#]s`<cell_read_at!wY@1!w5<6modulo!sF=of_na!#I;<9mod_small!z#K5!sOK7!#=4D5!#<oH5!#<oB1!#;~`9scs!#<#i=!t`%_of_rev!sud7pins_ok!#JE<prod00I!#4ri0K!t7A1!#>S+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#R<<;le_preorder!v/<:comparison!uD>!sL/2!#4Yev!xYe8vb_goals!uQ<3nat!#h4h;LmatchModel8pb!#VT%!u8Y7TreeMem8hv!sn&!toswb!#XEA=mod_pos_bound!#aH~it!#F0w8s!$?p&!zId3vf1!zJef!zJ&!#4odrg!sp$!#M8`!#G$&!#M6a7flat_ok!#LH<snd!t1a6sok!t0@fst!#?YJ>Riscv!sE+8store_ok!w[d>symex_!sv+!#<s4;Zify!#7w+w_iff_rev!#`s2Peano2le!#]~7!sk/5mkrel!}x34Znat5Nat2Z6inj_le!$PN@;bv_unsigned!t?B7!u+&!sMB9and_morph!#qC8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#Cy<to_na!#@Yd8!}q&!~ce;!z-&ound!#6=v4stC1!#PP`9sym_state!#Sml9!#5Kasentry00K!smh1I!v?k!#7+a3run!yie!uK$!t_%!#6k;6!#ua$!$,w=N00!#3x@5bv_eq!#9maregs!#7^\!x6+_r!$[@\!#=$,changed!soesr_pi!$8][!uM&5sr_i!#<cbinv!v~d4s_pc!sia9mem!#PV_!v2+_log!#XKV7CatExec6wbytes!#X'RZ_to_le_!sc%!u:Y!$<P4other!uD_D!}~%_!tmg!$CA&@!$U8,_mono!ueg<BRT!$`-+!swpmax!$4m9x!#XM[!#p_'B!$Jf1_w!#`NZ7RomRead<wr_ok_w!wq`!sr&:!sr%!#Be$!uy66!$5H$!}&[!#_s$=!$%-%!|G'!#D;6eq_tra!#5Hb6sr_get!t}a@cell_write!|n&!z+fB!s{-same_!#Dte:!$Ss$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Record BTH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) : Prop := {
  bth_ret : ret_ok ra;
  bth_L : BRH F S p PBL;
  bth_FS : sub_franges F S dsl_SIZE;
  bth_fr : call_frame F mem S (p_pending_buf p) PBL sp 144;
  bth_br : BR6p F mem0 S p PBL mem ds;
  bth_rod : trees_rod_clear6p mem }.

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

(* [comment removed for export] *)
Lemma tsize_elems : tsize t = 2 * E + 1.
Proof using . destruct t; reflexivity. Qed.
Lemma elems_range : 19 <= E <= 286.
Proof using . destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.
Lemma dsc_off_val : 2904 <= dsc_off t <= 2952.
Proof using . destruct t; cbn; lia. Qed.
Lemma SDA_range : AddrP.d_static_l_desc <= SDA t <= AddrP.d_static_bl_desc.
Proof using . destruct t; cbn; unfold A_static_l_desc, A_static_d_desc, A_static_bl_desc; cbn; lia. Qed.
Lemma STP_range : 0 <= STP t < 2 ^ 32.
Proof using . destruct t; cbn; lia. Qed.
Lemma EXP_range : AddrP.d_extra_lbits <= EXP t <= AddrP.d_extra_blbits.
Proof using . destruct t; cbn; lia. Qed.

(* [comment removed for export] *)
Definition GB : franges := [(S, dsl_SIZE); (SP, 8); (SP + 8, 32)].

(* [comment removed for export] *)
Definition CI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ trees_rod_clear6p m /\ agree_out GB m1 m /\ mapped m SP 144.

(* [comment removed for export] *)
Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell DPImg.psegs m (SP + 136) 8 (bv_unsigned (getr regs0 1))
  /\ cell DPImg.psegs m (SP + 128) 8 (bv_unsigned (getr regs0 8))
  /\ cell DPImg.psegs m (SP + 120) 8 (bv_unsigned (getr regs0 9))
  /\ cell DPImg.psegs m (SP + 112) 8 (bv_unsigned (getr regs0 18))
  /\ cell DPImg.psegs m (SP + 104) 8 (bv_unsigned (getr regs0 19))
  /\ cell DPImg.psegs m (SP + 96) 8 (bv_unsigned (getr regs0 20))
  /\ cell DPImg.psegs m (SP + 88) 8 (bv_unsigned (getr regs0 21))
  /\ cell DPImg.psegs m (SP + 80) 8 (bv_unsigned (getr regs0 22))
  /\ cell DPImg.psegs m (SP + 72) 8 (bv_unsigned (getr regs0 23))
  /\ cell DPImg.psegs m (SP + 64) 8 (bv_unsigned (getr regs0 24))
  /\ cell DPImg.psegs m (SP + 56) 8 (bv_unsigned (getr regs0 25))
  /\ cell DPImg.psegs m (SP + 48) 8 (bv_unsigned (getr regs0 26))
  /\ cell DPImg.psegs m (SP + 40) 8 (bv_unsigned (getr regs0 27)).

(* [comment removed for export] *)
Definition CLOBI : list reg := [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stree_dl : arr := match t with TL => static_ltree_dl | TD => static_dtree_dl | TB => arr_make 1 0 end.

Definition stF (FC DL HP DP BC : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => pb FC x | 1%nat => pb DL x | 2%nat => hv HP x | 3%nat => wb DP x | 4%nat => pb BC x
  | 5%nat => arr_get (sd_extra_bits t) x mod 2 ^ 32 | _ => pb stree_dl x
  end.

Definition FB : list (nat * Z) :=
  [(0%nat, 65536); (1%nat, 65536); (2%nat, 573); (3%nat, 256); (4%nat, 65536); (5%nat, 2 ^ 32); (6%nat, 65536)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300);
   (36%nat, 600); (37%nat, 600); (38%nat, 600); (39%nat, 600); (40%nat, 600); (41%nat, 600);
   (42%nat, 65536); (43%nat, 65536); (44%nat, 65536); (45%nat, 65536);
   (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 63); (51%nat, 3000)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [stF].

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
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac open_ci HC :=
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
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODF.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GB;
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
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia] end ].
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

Definition stC1 : cfg := CFG FB [] [EVar 1%nat] [(addr! (AddrP.f_build_tree + 0xa0)); (addr! (AddrP.f_build_tree + 0xd8))] [].
Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC1 VB fuel dirs rds pins pv FC DL HP DP BC.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition L1REGS (R : bvmap 5 word) (n mc : Z) : Prop :=
  getr R 9 = zw S /\ getr R 18 = zw T /\ getr R 20 = zw (S + 5300) /\ getr R 21 = zw (S + 2047)
  /\ getr R 10 = zw E /\ getr R 11 = zw (S + dsc_off t) /\ getr R 12 = zw (STP t)
  /\ getr R 2 = zw SP /\ getr R 14 = zw n /\ getr R 15 = zw (S + 3008)
  /\ getr R 16 = zw (S + 5308 + n) /\ getr R 17 = zw (T + 4 * n + 2) /\ getr R 5 = zw (T + 4 * E + 2)
  /\ getr R 19 = zw mc /\ getr R 13 = zw 4096.

Definition L1P : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EAdd (EVar 32) (ELit 5300)); (21, EAdd (EVar 32) (ELit 2047));
   (10, EVar 35); (2, EVar 34); (14, EVar 36); (15, EAdd (EVar 32) (ELit 3008));
   (16, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 36)); (17, EAdd (EAdd (EVar 33) (EShl (EVar 36) 2)) (ELit 2));
   (5, EAdd (EAdd (EVar 33) (EShl (EVar 35) 2)) (ELit 2)); (13, ELit 4096)].

(* [comment removed for export] *)
Definition X0 : deflate_state :=
  U (tree_fc ds t) (tree_dl ds t) (ds_heap ds) 0 573 (ds_depth ds) (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t).

Lemma pro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off t) -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m1,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_build_tree) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0xa0)) : word) m1 s6p_rom)
    /\ CI m1 m1 X0
    /\ L1REGS R 0 (-1)
    /\ FRM m1 regs
    /\ mapped m1 SP 144
    /\ (forall r : reg, reg_in r [2; 5; 9; 10; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof using HBR0 HFS HLb HRC0 Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_1p ()) [] "#<a5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004hS1AQ!t8$5KS1B!s~$!tK$CO1S1Dg005iS1Eg006ES1FQ15Q1DO2dO3O2g006hS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gg007mS1Jp,1Sg008JS1Kp,1tO1O2S1LO1S1M!t-/2!t--!v#,N!t'-N!t'$S1O!t-$p,2sp!tq13!si-3O1!sa-!s7%!tk&p,2raO3g009Vg00:dS1P!tE'!s%%1!s+1!s%2!sM/!tu&QO1S1RO1S!vT$!s$+S1T!s5/!s9%U!t:7!s/%TO1S1V!sW3W!tk:!sO4Xp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,1tp,3memp,4HBR0O=g00;lS1YQ1PQ1UQ1WQ!sk@3memg00<nS1Z!sy+g00>HS1[!s7+O2S1\g00?aS1]!s<0^g00A:S1_!s<$O1g00BSS1`!s5,D0S1a!s5,EMS1b!s5,FgS1c!s5,HDS1d!s5,I`S1e!s5,K?S1f!tM0gO<S1hO;S1ip,3Hcfg00LY!uf%!v5%!zi$MlS1jp,1pO1!v\+sp!wK1!wH%!}]$kO1S1l!wH%m!s,%nO7g00O:S1oQ1og00OUS1pQ1n!zs%2S1qQ1p!s3$g00P1S1rQ1N!|i'!s%/!yv&sO1S!|I$1S1uO1S1vO2S1wO2S1xO2S1y!t5%PNS1zp,1Fg00QXS1{!u0&nO2S1|Q1nO3S1}!sR%R5S1~!un%Q!sB'20!sB%S:S21Q1pQ!}u+STS22O2S23Q1|O2!u4'p,1SO!s>$4Q!sX'Q!v[1O2S25!s[0!sG+!s`%6O2S27O2S28O2S29g00T]S2:Q1>Q1>Q2:!#57$U7S2;Q!#67%8!v%$2<O1S2=pB1000S2>Q2>!u6%UYS2?Q1Pg00V]S2@p,2fxf9!~}$<!x77!s+2!~U/kO1S2AO1S2B!|x+2C!}11!s;%DQ1EO3S2E!|7+W_S2FO5Q!tP'1!tP=!s%'!t%9G!t%&Hf0Q2FO5S2IO3!ub%XkS2Jf0f0g00ZBS2KO3S2L!sB%[YS2Mf1g00]4S2Ng00]RS2O!ym%3S2P!sM%^0S2Qf0f9O2Q1oQ1~f0!y%,R!w:$5O1S2SQ1?g00_HS2Tg00_hS2U!tF$a0S2VQ2S!#6~&N!t}&WQ!s=0BQ14O1!sB&X!sB4k!sB+Y!sB1!vw'Z!sY4R!sY+[!sB41Q1QO1S2\!sJ+]!sJ42Q!|i$2^!sJ+_!sJ4t!sB+`!sB49O1S2a!sE&b!tQ78O1S2c!si+d!sJ4l!sB+e!sB3!z5%f!sE&g!u47CO1S2hO1S2i!sM&j!tT7!yk$!sG&kg00aPS2lQ2SO1O3!s$=S2mO2g00b0S2!xz$o!#<Z,f1O2S2pQ1@f;f1O2O3!}>%i201rpB1120O2!s$'i212m1pB0121O2i221R!s3$2O2f0Q1yQ29!z8$}Q28Q!~Y/!~3'Q!~-$!|W+=Q!|t'!{u$Q!{u&Q!{_$Q!{>$Q!{9$=!{9%2RQ2SQ!u6+!u,%?!u,/!u$3!tz'!tu/!tl$1oQ20Q27!tuGA!tuKA!tu>C!tuR!tl%1oQ24Q26!tuGE!tuKE!tu>G!tuS4Q26g00bPS2qQ1i!#49$bkS2r!tZ%O1!s9%dES2sg00eMS2!#@N'!sG$3S2uQ20O2S2vO2S2wfAQ2qQ!sg-2vp,4HRC0!s>$uQ20g00fdS2xQ!sr'O2f5O4O4O4Q2J!t,/Q1h!u}%1iQ2w!vfGJ!vfKJ!vf>L!zTS!tl$1o!um1!t}GN!t}KN!t}>P!xeS!tt01o!w\%!t}GR!t}KR!t}>T!t}SuQ20p,3HLbg00h1!#D[$!#G<-O4Q1o!s%$pQ2N!#AG$S2y!s5$3Q1wO2O2S2z!sK/!#A7,!s7$5!sM+{!u/$1!sc'!sM2!#BL+|!sr$zp,1F!#C&%!#8_%!#8Z$}O1S2~O2!s;$8O1S30!{1&!sY6!#?m2!s2+HO1S31O1S32O1S33O1S34O!s7$5!#@''2Q1N!t&A1Q!sU1B!#G^$36O3!sZ+!#D`03!wU%S37O2S38O2S39!y8GW!y8KW!y8>Y!y8SzQ39!st${Q3!#:[G[!tuK[!tu>]!tuS!tl$1oQ2|Q3!#:[G_!tuK_!tu>a!tuS|Q37g00i4!#QIMQ1hfFO<!#8}$j:S3:!sc1!#7z$!s^%Q1hO8S3;!sS%kFS3<Q1P!sJ,Q1hO4S3=!sF%lQS3>Q1hO1S3?!s9%mi!sV/p!sV&@!ux$s!tw03!#:B$3AQ1oQ!#N&&!t2$22O3S3B!s>/!{j4S3C!#Lg$o3S3DQ1?Q2=!t%&f0O1g00oLS3EQ2<O1S3FO3O1Q!sN,3memf1O1Q!s@%!#By&31x!wK$3S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!xB%3;Q3M!yCGd!yCKd!yC>f!yCR!tl%1oQ3=Q3L!tuGh!tuKh!tu>j!tuS!tl$1oQ3?Q3K!tuGl!tuKl!tu>n!tuS!tl$1oQ3@Q3J!tuGp!tuKp!tu>r!tuS!tl$1oQ3AQ3I!tuGt!tuKt!tu>v!tuS!tl$1oQ3BQ3H!tuGx!tuKx!tu>z!tuS!tl$1oQ3CQ3G!tuG|!tuK|!tu>~!tuSCQ3Gg00on!#8eI!#cu/Q1\Q1^Q!#bU'Q!#bP'Q!#bK'Q!#bF'Q!#bA'Q!#b<'Q!#b7'Q1gfcOGQ1og011<S3N!#8]'!#^l'12@S3O!#ic'3PQ36g013SS3QQ3Qg0142S3R!#B%$Sg014QS3T!sV%g015eS3Ug0178S3VQ1\O2O7S3W!wl$!t<0Q3PQ1NO2S3XQ36Q3SQ!sl'Q3UQ3VQ1^!sb%Y!sb5!#D/7!#C7'!#\q43ZO2S3[!t6$Q!s%$SO1S3\O1S3]!#Ve&!#]a,2c!sa,^!s,%_!td'!wN'!tk%`!tkD!#kC11Q2h!t',aO1S3b!s6,cO2S3d!sd$3O1!tx$RO1Q!tL,b!tL0e!v9M1Q!#G/$fO1S3g!v<-2Q1NQ3SQ2a!t2'c!t20h!yD%7VS3i!u]A2Q3a!t#,S3jO2S3kQ3]!zq,O5S3l!u'$!sr?2Q!v2/mO2S3n!sm$a!sm-o!smF!w=+3!#hY$3p!uo0!xz&!s%%]O1S3qO1S3rO1S3sO1S3t!|S,O5S3u!tAG!u6%4!t7-!t9$t!}<,O5S3v!sn2Q1LQ30O2!u]$gO5S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40!#@{%WQ4!#Q@Fp+01B!#5\I!sR$!#5_<p+01D!#5bR!tu$1oQ3YQ3~!t~JF!t~NF!t~AH!t~S!tu$1oQ3`Q3}!t~JJ!t~NJ!t~A!#YGR!tu%1oQ3eQ3|!t~JN!t~NN!t~A!#YHR!tu%1oQ3hQ3{!t~JR!t~NR!t~A!#YIR!tu%1oQ3lQ3z!t~JV!t~NV!t~AX!t~S!tu$1oQ3oQ3y!t~JZ!t~NZ!t~A\!t~S!tu$1oQ3uQ3x!t~J^!t~N^!t~A`!t~S!tu$1oQ3vQ3w!t~Jb!t~Nb!t~Ad!t~SvQ3wg018Y!#Eb~!#EbIp+01IOGQ!#<D2LQ3tQ3PO5S41!#;n52aO2S42Q3tg019fS43Q3Vp,1t!uF+i241tn0112400030!s#$S44O5S45!vo%41Q45!wvJg!wvNg!wvAi!wvR!tu$!uR$43Q43g01;AS46f0O1Q!#eh$!#Ba12\O1S47!#Au'48Q3Of0!#Co$!sW%J!s8&g01<ZS49Q36Q3T!sJ%O2!#Aw8!s+&HO1S4:!#@j/!t3$;!t+,!#F9&!sw&Q1p!s2&Q3_!u_'!v4&!v1%k!#x<&I!#x2$4<O2Q1G!#B;'Kf1!th$1O3Q!$1cOQ!$1^%f2Q!$1W%f!tJ$]!s2-!{0if!sx+O<O;Q!#`Q@!tc&3!tc+3!tc-3!tct3!tc$8Q!#aa3!tV&4!tV+4!tV-4!tVt4!tV$4Q3>!tI+5!tI+5!tI-5!tIt5!tI$1!#M@63Of6!#Ho$!#Q9%f6!#Q7+!tk&6!zs$7!#Qv2!sh,7!#ma&!sm-7!sm,!uN&7!sm'i!sm71Kf8!tW%!#I|&!u3&8O2O5!#K<7Kf9!#Jz'!tZ+!s9$!sW4!sZ-:!sZ$2a!s_%43Q3Vf:!zk+!#632O5Q1?Q3Vg01=7S4=g01>;S4>f;O2!sc&;!sc=3i253CsdpB1125i264Cdyn!s4$6i273Cmc!s3$7i283CDL!s3$8i293CFC!s3$9i2:3HT!s@%:i2;3Ha!$'#$;i2<3Hs!sg%<i2=2HB!s2$=i2>3P11!s3$>i2?3HttpB212?f0Q46g01?GS4?O!#6@&48Q3OQ4?!#5z2!s9$Q!#5v&!sG&O2Q!#5D7!sf+p!s3'!#5F:jQ4<O2S4@!#5;/!sf&S4A!#5?\Q4?!zs'Q4?O2S4B!z<'!s6&C!|hq!s|&DO<S4E!#5OB4E!#4454E!~q%4E!}V;!v7+F!|k+!v}&!|l$4B!}R74F!}E1!sX0C!}=74A!}0+4D!|N24A!|9$F!|e54A!|X+1UO5g01@bS4G!~U$U!#=_%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!zp%!zn%A<S4H!zn3H!zn5H!zn0H!znAH!zn/H!zn7!za4!sY$S4I!za_H!za,HO2S4J!za,!s6$K!zas!s|$LO<S4M!zaDM!za7M!za&M!za=!v7&N!z/-H!z/,J!za8N!za3!sX-K!za8I!za,L!za3I!za$N!za6I!za,WO5Q!z\&W!z\mBWS4O!z\3O!z\5O!z\0O!z\AO!z\/O!z\H!sY$S4P!z\_O!z\,OO2S4Q!z\,!s6$R!z\s!s|$SO<S4T!z\DT!z\7T!z\&T!z\=!v7&U!z&-O!z&,Q!z\8U!z\3!sX-R!z\8P!z\,S!z\3P!z\$U!z\6P!z\,X!z\,X!z\g!#?u%103010101p+0!#Q&$OftfpflfWfSf6f2f1O:i2@2t0!s^$@!#A$$Q4=Q4>!$SD%4VQ44O3g01D2S4W!sE$4Q3V!u\12Q3tf0O5i2A1z!tX$Af1Q4Vf0O6!sP5Q4VO5g01DPQ4>!sB+g01E\S4Xp+01L!tL$6Q!#R~14V!#RY$Fn!to-YO5S4Z!sQ31J!sT$!w^$tg01H2!sY+O5S4[!sV9!wX%]g01I6!#rg%5S4\!sS:iO2S4]!sV%JUS4^!sY,_!sV61BQ1SO1S4`O2S4a!s^%Ko!s[,bO2S4cO2S4dO2S4e!~}%4ZQ4e!#T^In!#T^MnO!#T^>20!#T^R!tu$1oQ4[Q4d!t~I22!t~M22!t~A4!t~S!tu$1oQ4\Q4c!t~J6!t~N6!t~A8!t~S!tu$1oQ4_Q4b!t~J:!t~N:!t~A<!t~S_Q4bp,3HspQ1yp,3HttQ!#;o,!#|V'4fQ!#;s,!#{O%!#;t&!sL'!#;u:!sF'!#;v$!#|4&_O2S4gO2O2S4hO2g01MN!sa&2fQ!}^+2S4i!t^$!s7&Q1BQ3^O1S4jO2S4k!s`$Nn!#5l%!t,+1JQ49Q1N!so-!t`'O2O3g01P!t<'4;Q!$iu,4l!u3$K!t<,!#v5+!#wF'S4mO2S4n!tK$Qn!uh'UQ4VO2S4!s}%!#8w$S4p!sL$SL!uS'NQ4YO2S4qg01TjS4rQ4YQ!$bD+:O1S4sO2S4tO2S4u!sd$UFS4v!#7/-!#?=$!$DS3!#|&/1S4wQ!#7R$dfyg01VWS4x!t6$vO2S4yQ4rQ2!#Co$S4z!tk&1vO2!s?'wO2!yb+000S4{!sK'!sY$|g01W?S4}g01W[S4~!t&%f1O3pB0000i2B2Ha!z/$BS50Q4|Q4}!si'!t'/!sF$1Q1Ei2C6__sat1pB212Ci2D!s6%2!s6$DS52Q4}p-0Q3VQ2lg01X?S53O1g01XkS54Q!s3&YKS55Q3Vf1O2S56g01YiS57Q3V!sE$ZGS58g01ZkS59!s;'[VS5:g01\5S5;Q5;g01\US5<g01]5S5=Q!sQ&Q5:Q!sG$Q!sB%YS5>!sB:^=S5!#WH%^hS5@!u,$NO2S5Ag01_KS5Bg01`2S5CQ3VQ13O2S5DO4g01`US5EO7S5Fg01a5S5G!t27f3O6S5HO7S5IQ3EQ5;O1Q5FO8g01aY!sX,<O2S5Jg01b;f0f2Q4GQ2Tg01bmS5KO2S5LQ1?!s9%cMf0f2O2Q5KO3dg01d9!u,%f1O3O4S5Mi2E4__ff!wZ$Ei2F8__varmap!s8$Fi2G5__wi!#X#$Gi2H4__x!$\S$Hi2I4__p!s4%IS5N!x<&!|,'f0O2S5O!x#%P!s:&!s3$Q!yF-H!s+$IS5Rf0!#4G$!#EG$wO2S5S!yt$S5Tp,1Sp+01]O3i2J7__arith!td$Ji2K;liafast_de!u0%KQ!yv1!yd$Q!yl&Q56Q!yX&Q58!wS7Q!y:9Q5HQ!y89Q!y3'dXS5UQ3VQ5DQ!y<%!u@%VO3S5WQ!y<$e;S5X!sJ$!sG$!}:$5YQ10Q1uO1O3S5ZO4Q!yJ%[O7S5\!y#,!tL>Q!t-$Q!t%&YQ1<O3S5]!sq&O8Q5JQ5M!xY%!xM%!xD%!x<%!x4%!x1+f!$n$%f0!u7&^!wQ&_O2S5`!sC&1!sC&a!#5N,;O1S5bO2S5c!~w0!xW&f0Q2y!x=-!x2%!w{%O:Q1!$TJ&5Sg01e^S5dQ4>O1O2!s>%g01fdS5e!s;$p,1S!#:,$4w!}D&fO2!sQ'!si%gjS5g!si0Q1JQ!s9&!#6x,SO1S5hO1O1S5iO2S5j!t+&!sy%O2Q!#7_0!$l+$!#7=%ep+01`!z2z!xa@!yX%nO2S5k!xl$D!yQ+lQ!#3U$m!yTJA!z\%i3S5n!{$'kO3S5o!yYY!w1$n!~d%p!~W%q!#9&&{f1!u+&r!y;:1x!$uT%3HspO3S5s!y@/S5t!~@~!~@=!v3$BQ!}W-uO7S5v!w%J!~x%o!vv&w!sq$!}W'S5x!}ZWf0!}O&yO2S5z!{F'r!v}&{Q5cO2S5|!w'9q!w'2}!w'1~!}H/1J!$t`%2S60Q!}N2Q!}I&!$y|&Q1n!}H%61!}H-60Q!}C35j!sY%!sN%O2Q4WQ1=!%,S+!s3$?Q1=f0Q1GQ60O1S62O3i2L1b!v/$Lg01iVS63!v4$=Q1G!sd'Q60!#UA&!$z`%Q1GO2S64!yS%!yPC!xwAg01j3S65Q5w!x1&!x+A!tV$?Q3Vf0!vj${f0!vl&6!s-&7O3!wg%f0!ut&!#5t/8!#J<%DQ2WO2p+02AO6!#lc-2DQ1OO2Q6!#G@$jZS68g01k;S69g01lDS6:!#UY-mKS6;p+02Eg01nP!v,$V!$$t$S!s0%Q3P!s/&1|!s/&!#I7'!s5%2N!s/~!s/24!tn&Q4Y!sA3!#I_'2l!wx$!$vr>!s$/S6<g01nmS6=O3S6>g0205S6?!$,Z4!#_Y4O5S6@g021MS6AO4S6BO3S6Cg022RS6Dg023[S6Eg024bS6Fg025kS6G!$CW0!s%_tO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`Q!uA_!sj%aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1O2S6tQ2NQ4`O3S6uQ6EQ6GQ!t>%vQ2~!%&\$6wO2S6xQ2VQ69g0274S6yQ!s`%3t!sX$!tu$zO4S6{!sM%Q!sH&a!sH'!tL$|O4S6}!sH'D!t>$|!tO,~Q!t9$70!sj-|!t4-qO1S71O4S72!sH1iQ3]!sH$cO1S73O4S74!t}+8=Q2ng029Fg02:8S75Q2NO1Q!sN%6Q2lQ69O1O3S77O3S78O3S79O3S7:O3S7;O3S7<Q!#bK$1L!|b$!#8<'LQ4`O2S7=!#8J%2~O2S7>!#8/$60f0O2S7?!#W0%A!#6R+!s%%2VQ53g02;AS7@g02;mS7AQ3Vg02<VS7B!sM$\O2S7CQ!s?$Q!s:&SO2S7D!s4'!$Pk$O2S7E!}g$7Fg02=?S7GO2S7H!t5%Q7@!sj1]O2S7I!s:'!ss+RO2S7JO3S7KO3S7LQ!sl%M!sl'!s/+H!s8=H!sSF!s\e!#:5$O!#4qE!#:Y&g02=kS7NQ3VQ!#S9$2O2S7Of1!s5&3O2S7PO4S7Q!#ATXg02>IS7R!#E~U!#A0$!#E-$!#S$$!%<$%2S7S!#AF$7T!s-&UQ5B!#FX&B!$7},!$8=4!s%'2A!$8;2!#Y3,7VO2S7W!#=:&!u5X!t[/2!$9c,1!$9r2!%9x+!tV5XO2S7YQ5BQ7T!#>p'!tE@!#II$A!#DP&7ZO7O7S7[!u;X!vv0UO2S7\!v2`!xA$7\!sx&5iO2S7]O3S7^!uY1!u+'_O7S7`!#GP+!#HfO!tpXW!tW$!xh`!wv%!#Ml'!t?BV!wv2a!up%b!u5_!wk`!wR%!u5,!t`'cO7S7d!wRZ!|9F4;O2S7e!tK$!~M%2!~M+f!v=+g!u3Bf!zo,4mO2S7h!sa+iO7!u4C!w:^!}UI7S!#Sx07jO7S7k!tf+!#6#]!#\1&7fO3S7l!u{'`O2S7mO3S7n!tI$!}9%T!sE&!#=5$oO3S7p!u7I!~p$7l!sS&O7O8!s$%!#L7@i2M4__x!#>5$Mi2N4__x3!s4$NQ!#>='!#PF/{f2!#LR$7q!s-&rQ7V!#Ok'7XQ7q!#Ok'S7s!s>'rQ1U!#ZV-1U!#3o%t!sW1uO2S7v!#\+,a!t,1f1!#Zh'S7w!sK,!t+-7t!sK0xO2S7y!#mq'!#<'$zQ1pf3!zK&{!tg-f3!#^H$7|Q1{f5!uZ&}O2Q1pf5f3!#Rb,1JQ1Jf4f5O2S7~!xB$!vA&!#Om%80!x8$!#SM%JQ8!#P5$Q7!s;$!#l6-!s+2!#U0&M!s+$N!#PS%!#M1'p,1Sf3f4f7!#x0$7!#Pk-!#Cv%2NO2S81g02>mS82Q1LO1S83O6!u3+g02?NS84Q6BQ6tO2S85!u:+!s<&vO2S86!zM%87!u>,!uV'8!s4$5!t;$O2O2eQ!#QM,!sh$xO4eQ68Q69Q6CQ6{Q7;!#Ey0:Q54!%&u$89Q8!%Eo$?Q2;Q89O1S8:g02@SS8;!#`=,G!%'2$tO4g02ATS8<Q89f0O2S8=O3S8>!$Dq&2B6S8?!$Or$PO3O2i2O2bs!{F$O!#Fk&g02C3S8@!t/-!$Uf%Q3PfN!t|&3PQ!#UK&Q3Pf0O3!#GQ5!#W$2!#CH$7Of1g02D>S8A!}v$O4S8B!#WBH7lQ65!~6,!#\CEM!}k'!sf$1Jf0f1O2S8CQ8C!#W;&!yr%f0!#y/'!#dO$S8D!y_/g02D\S8EQ3P!#g;%49Q30g02E<S8F!#Qk$8G!|s$8HO2g02E\S8IQ3PQ8H!#`c/!#Jh0!#IY26HO2!#Ij0!zL$JQ7JO3O3!#IP$8K!sc93s!sc'g02F?S8L!s1&h!sD$6O2S8M!sR'rO2S8NO3Q7K!t$-O!t$&!s/+!tn3J!tn+8J!s@'E!tl$S8P!so-Q!so'Q!sx3!t%5!sp,C!u^1R!skE!sJ,R!sJjK!sJ=K!t:~!t:6!#MDL!s$G!}A3!#Mi,4O2f2Q!}I+f1Q7PO4S8S!#MhB!#FxD!#Bn~48O2Q5BQ!#B[+8T!suY!#?Y$fg02GQS8U!t1,!|C%!#OE'7O2S8W!vl%BQ7e!tF+X!#oO^!$+$&S8YQ5BQ8!#IR&S8ZQ!#|F96O6S8[O7O7!#DaD!thXk!uW$S!tX+\!#DdG!#mX'8]!tf]FQ5[O7S8^!yrD!#El+!uZXA!#DW/S8_!#9wBg02H4S8`!#oF+!#E4+!#E8D!#:2$!#E$$i2P4__x4!s4$P!#oi/!s%+7vQ!#C2+8f3O2S8a!$4X'f3!$4Q$f5O!$4J&S8b!$4M0f5O2S8c!$_+%!$4j'n!s>%dQ1pf!%Oi$S8e!sE+2Nf4O2S8f!t6&4Q4wO2!sM&g!#DM-5!#DM$8hQ1{f7Q1n!#Cf%f7!tc&!$2r'1Jf6f!|K$i!$16$8iQ5c!#D$A!#D4=!s+$P!#rP'4g!$5r'!#DL$!#=c-f3f4f:f;p+01`!#DS$;!#n@/3O6O8Q81Q!#DA$:Q!#B\-8:Q!#BO0!#DA&;p+02FQ6>Q6@Q6AO4S8j!#Dj%k!#D3$!#Bv$Q8=O3!#?i%!#B_%84Q8jQ6zO2O3!#BY%O!#D_6{!#D_0}Q7:Q!#B{-!$FI&Q4VfK!#B{%4!#A$,4V!#B{6!#rz\Q65!#V3-!{R?S8l!tV+f0!tU%1!s>$mf0Q4V!#rc0Q8EQ4VQ8HO2Q8I!s1%!u#I!#5Hl7\!#RV08n!v,D!#\g+XO2!s^+oO7S8p!#4HCF!t,D!#3n0S8q!#3gB!tY$!$=C%!#Iz$r!#|:%XO2S8s!}H%5QQ4rf1!}6&S8t!|s/!wc$f6O2!|06!|$HkQ2a!{bF|O2S8u!{eA}!{e070Q79!{K0!#46$4aQ7>O2Q!#ky2p-0!#6O/!#B5$!#EJ+N!#EJ,EO!#EJ+v!#B_&!s/=!sk6I!#F70w!sP3!#HC%qO2S8xQ7L!sP&!t$'!sV48xQ7F!sK+!#D78!#Mr5!s1'Pf3!#CU+O4!|>[!#?b85O6S8yQ!#jPb7f!#j8$8z!s-&{!#aPj8z!sj+Z!#AY_8[!u\_!#Da$4O2S8|Q5VO3S8}!uYl|!sj+a!uYI!#4A-!#b9l!uH%!w7,!u1Af!u10!u&-!w+^DQ7mO3S8~!#ar+8zQ7oO3S90!teH!z7%!#8H'!#agJ!#CU-!#CG$i2Q4__p!#45$Q!#4/21of3!#`2&{!#`20Q5r!$2K-1of5!sB'|!#`\13!$<k-!#8;'!#BV%2!#:$$!sU'!#Bw$4!#Bw,4!#Bw%!#CI'4!#]}'7}!#`/07}!s^$f4O!#`-O!#Br$!s+$Qf0!uf'S!#c?0!$?'/S91!s?&60!#dm1!$5Z,S92!$ec$2spQ4Vf3f4f6!#CT$9!#?1/!$^X%NO2S93Q82Q4VO1S94!#`|,!#`a&|O2S9!#`w%!#`a&!#`V$9!#`V=70!#:602Q78!#:60!#;n,!#_g&!#;E&4Y!#;:-!#:N%!#CZ/VQ3tQ4YQ4YfG!s}'YQ!#CZ+Y!#CZ38lQ!#B4$Y!#B45Y!#B4+Y!#B4y!#@XH!$HO'0Q1:O1O3!#Ag&96O7S9!~j,!#@vK5OQ4rf0Q4tO2S98O2Q!#@Z4Yf5!#@Z793Q!y%%!#@bFu!#IFG71!#IFA72!yO14Q77!xj1]Q3]!$9A+!s/'f!#gM&!s@+!x|,!sI'!y&<!$[g&!y05!$\a'!#cV+Q8F!%SS$99!}&%:!yQ&!sR'9:!#He~!#He6!#rc%f!#[0$!#Hm+9;!#HmL4j!#Hm+9<!#9m,97!#GyL2ff0O2S9=!#Gy$4jO2S9>!#Gy04t!#6'/!zB&!wj'9!#G|\uQ2i!z@%]!z@?3!z@C4!z@1!$5_'!$JUx9;!$N'$9?!#?a+!wz@AQ8`!#<w,!$MpQ9=f1O2S9@!$`o$f1O!$M[84k!wZ/!$Sr/Q4r!#8k%!$9$%O2!s6'3!#8[86O4eg02H[!vr%O2O6!s$/g02I<S9A!s[0!$:f%xQ7<O3O4S9BeQ9Bg02JD!s?$!t1-8jO3!sV&76!s/'!$;-%Q!$;Y'!$<++!$<W'!$=&'x!$;3+!s$/S9Cf0O4Q!ti/8jQ9CO4S9DeQ9DQ2qQ!$Gm-GQ2ZO2S9EQ!&Sl-o!sJ24<O2S9FQ1MO3S9G!sG52WO2S9HQ62O3S9IQ4}O2S9J!$I1$FQ2qQ9GQ9Jp+02E!s4$IQ4}f2Q1E!&5C%!sx+!tX$!#Z&+G!#Z&-9KQ6`!%EO&!sW+F!sW&9KQ6t!sD4H!sD-FQ6vQ75Q1nO!yj$L!sT&4}!#>T$S9MeQ9Meg02KSQ9K!uR&Vg02L\S9N!#q/$M<S9OO2S9Pg02NES9QQ3VQ9OQ1DQ6`O!x6$9PQ!s=,IQ6t!s=6NQ9LO4Q2lQ9P!x7'S9RO3S9SeQ9S!wq$oQ2yQ4r!$jZ7!s%~!s%g;O1S9TO1S9U!$8g'9!&U|'S9WO1!s$AS9X!sIC!s$AS9YO1S9!{G$!&-|%!#cC'3PO2S9\Q4rQ3PQ!sJ%]O2S9^!sM01|O2S9_Q4rQ1|!sM&`O2S9a!sM0!$rZ,9bQ4r!$rZ/!v-&!$<+$l!tk,cO1S9dO2S9eO2S9f!sx0!#Fj$g!$o=&!sl$9c!s_%hO2S9iO2S9jQ1oQ!s+A1oQ!sm/9WO1S9kO2S9lO2S9m!sG$!s+4!s\212Q9Y!tK%nO2S9oO2S9p!sL$p!u,04VO2S9q!uy$V!vN&rO2S9s!sM&4!sB%Y!tZ$XO1S9tO2S9uO2S9v!tH3!sf%wO2S9x!t50!$uT,9y!wc$!$uT6!w9%3f!y&1zO2S9{O2S9|!#4V%!s'$~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2Q2qQ2yQ9[!#B>%5NQ5Rf0Q!$lS+c!#:H1!#=Ha!$j\J!#I3$@Q3!wi&:@!#B$&:A!#=7O5`!#AZ$!sl%B!#=07!$iz+!ud2O4Q2qQ9^Q:?!s/$\Q9]!#`u-!s%+Q!$&=;CQ8P!#`-&:C!sE&!s/9!#_U0S:D!#_P+!$JBYQ7[Q8yO7S:E!#\yY7bQ8[O7S:F!#]bZT!#`^:7O6S:G!#^c\\!t#;8O6S:H!#xW_!t#99O6S:I!t#-8_O8O8S:J!#ZWX!s+$Qi2R4__p!#M_$Ri2S4__p!#wH$Si2T4__p!%:r$T!z3<1oQ7sf!~j$K!s3$wf!~m$LQ1oQ8af7!#9Q$8d!&]I&8ff;!#Vw$!#u|$5f6O2S:M!#Yi0S:N!#YrR!s+$R!s+$S!s+$Tf0Q5TQ1xQ4h!#Z5+!#\K/!#Z50:O!#Z5+!#]D0!#Z5-:P!#vp56f7f=f>!~#%=!#4e7!va<!}q6!$WX&8L!s+$MQ7CO3Q!$35-:!$2?&!s/9!~/1!~++!$-^D!#g>=_!{>\:GQ7c!sd]H!td<!$,[;8ZQ:I!$+[`!}?9:O6Q!$'q^!s|9;O6Q5[!s|/!#g|?lQ8`Q!#:6'!$&lV!s+$P!~j/!~b%!~Z%!~R%i2U4__p!%FN$U!{$B1of4Q7u!#fJ$6Q7!&;@$f8!~Q$b!s+$cf9O!#fm';Q!$&_%f=Q8g!$%Y$:MQ9Z!$%WE!$%Q=!~i;!s+$Uf0Q2yQ1qQ4gQ4fQ91Q92!$%~>!~40?!#=55aQ:>!s/$_Q9`Q!$z'd!$y7Jo!xo2!#?|NzQ4rQ5r!w11!#?z'Q!$xJ0!u^&fQ:=!s/$bQ9e!u[b!#Xj-F!u1P9@Q!%2R6!#X/1<!#Dep!}~:HQ!#_>/!#E%Ld!#`$'!$}}T9>!|7$f1!sm$!v$9i!v$<!x:&jQ:<!s/$gQ9ig02Ne!t-$pg02OS!s1+PHO3Q2NO4S:RQ4Gg02Pmg02QSO2S:SO4S:T!st';Q!s2,:!s2-9!s2-8!s2-7!s2'mQ:6!tX'lQ:RQ!t#%U!sC'5Q!s2,4!s2-3!s2'pQ:2!sg'o!sg,V!sC'1Q!s2&sQ:0!s/$qQ9r!y$y8nQ5!#D$/!{BJS:W!#`_+8r!$V{$!%:x6:Xf0Q4pQ4V!#`R3!{I{8oO7S:Y!uJ+!#LoQ!zr$8sO2S:ZQ!#Lo94o!uG6!zh&vQ9~Q2qQ4qQ9u!#P514uQ4Yf8!~J~!~J06!~JXtO2S:[!~M]8!~M+t!~M;q!u}6!v]&xQ9}!|+'w!|+'!s7$|Q4!s@%yQ9{!vSz!#@O?e!#oA/!|GY!|D,!$`$$0O2!|K<f0Q4n!#XV'f:!yM~!yM/!#qfE!$iB'!ywXz!#9C]!#r3$mO2!y{+z!y{;l!vY<O4!#hu'!s$E!#]<-g02R9S:\!#iA%H!#iA-:]Q6_O2S:^!#DF%^Q9Z!#Dg%!#]}+:\Q:]Q6aO2S:_!sO&_!sO>bO2S:`!sO&`!sO>cO2S:a!sO&a!#=H$!sO8dO2S:b!sO&bQ9h!sO;eO2S:c!sO&c!sO>fO2S:d!sO&d!sO>gO2S:e!sO&e!sO>hO2S:f!sO&f!sO>iO2S:!#HW&g!sO>jO2S:h!sO&hQ9k!sO;kO2S:!$L+%:i!sO>lO2S:j!sO&j!sO>mO2S:k!sO&k!sO>nO2S:l!sO&lQ9n!sO;oO2S:m!sO&m!sO>pO2S:n!sO&n!yT>qO2S:o!sO&oQ9t!sO;rO2S:p!sO&p!sx>sO2S:q!sO&q!~S%2!#qN'!s$ES:reQ:reg02S>Q:]Q2VQ9Ng02THS:sQ3VO2S:tQ9QQ!s4$Q6!|T$4S:uQ2VQ!s@0a!s@&v!s@4b!s@&w!s@4cQ9dO4S:x!s@4!{G$4S:y!s@4e!s@&z!s@4f!s@&{!s@4g!s@&|!s@4h!s@&}!s@4i!s@&~!s@4!zE$4S;0!s@4k!s@&1!s@4l!s@&2!s@4m!s@&3!s@4nQ9nO4S;4!s@4o!s@&5!s@4!yC$4S;6!s@4qQ9tO4S;7!s@4r!sZ&8!s@4sQ9zO4S;9Q2lQ:tO1S;:!#|$0!s$=S;;O2S;<eQ;<Q2qQ!$+j+NQ!%A3HQ3Rf0O7S;=!{G%;=!~5&S;>pB1123Q1o!s~X!%8?$!t'%?!t'&?!t'+@!t'%S;A!t-[S!t%%B!t%&B!%~2%S;C!t%'D!t%[\!t%%E!t%&EQ1BQ9UO1S;F!t1%G!t1'H!t1[]!t1%I!t1&I!v7+J!t%'K!t%[q!t%%L!t%&L!#5Z%S;M!t%'N!t%[r!t%%O!t%&O!u++P!t%'Q!#te$;RO2S;SO2S;TO2S;UO2S;VO2!$$4$TgS;WQ1\f0O2Q;>epB0123Q2qQ;AQ;VQ3VQ;WQ1^!sF%@!sF/DQ;U!sk%V@!t|,!sO%C!sO/HQ;T!sO%WH!uC,!sO%G!sO/KQ;S!t@'c!sM0J!sM/NQ;R!sv%X!&i2%g02YH!#Bu%0O3Q9tQ1EQ4}!#FA3!$R6%!#FF+!$3YD!#K|'!#E+:Q!#y{%tO2f!&#p$Ji2V7!%do%!s7$VO3Q;M!u:/Q!$;O%;Wg02Zg!u\%P!sH'!#Dw2!y;2g02\DS;X!#D`%J!#D`-;Y!#3N$3S;Z!y2&Z!y2&!#3K8;XQ;Y!#3&,3S;[!s_&[!s_GS!sZ%\!sZ&\!~[&!sZ@\!sZ%]!sZ&]Q!~+%!sZ@]!sZ%!#G/%;^!tjGq!sZ%!#G:%;_!}6&!sZ@r!sZ%!#GE%;`!t61!#?R2S;aeQ;aeg02]J!wV&I!wV-!#9Z23RQ9k!s=6!&rO%!sB8SQ3_!s=6\Q;F!s=6]!sk9!#;V$!s=4r!sT%!#;-32S;beQ;bQ2qg02^TS;c!$8:+;YQ9Qg02_]S;dQ2TQ6wQ2nO4S;eO4S;fQ1oQ!sV4Q!sQ&u!sQ&gO4S;h!sQ@~!sQ&iO4S;j!sQ@EQ6`Q3jQ3cO3S;k!s_&lO4S;m!s_Cv!$+</!&xR,;n!%R/$;oQ5KO4S;pO4S;q!svH9TO1S;rQ;!sg$s!sg&tO4S;u!t_Q1t!t_,vQ;rO3S;w!sv&xO4S;y!uWR!&zx$;z!s,%{Q;vO3S;|!sy&}O4S;~!syN!&\c&S<0Q;{O3S<1!sq%<2O4S<3!sqE5iQ<0O3S<4!s_&5O4S<6!tRO!&]2%S<7Q5iO3S<8!sq&9O4S<:!sqK2}!sl%;Q<7O3S<<!sl&=O4S<>!slImO1S<?Q<;O3S<@!sg&AO4S<B!v%FbQ<?O3S<C!s_&DO4S<E!tHH;zO1S<FQ5bO3S<G!sg&HO4S<I!sgH5hO1S<JQ<FO3S<K!sg&LO4S<M!sgE2~Q<JO3S<N!s_&OO4S<P!}mImO3S<Q!s_&RO4S<S!s_Fm!~N%<T!s_&UO4S<V!#A-$<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<g!$6h$!#8{$7>O2S<hQ!%kI%!sV$i!#^|b!%s^N!%oa+7oO3S<j!$6Y&<k!#u[P!%sH'JQ5r!%?I$<lO2S<m!#ui6!%s:0<nQ5~!#]d%!sk'84Q;Y!%@A$<o!sv&pO2S<!t7$1JQ<o!%B\$!vS%rO2eg02`dS<s!s_$wO2eQ2Tp-0g02ajS<t!xb&;eO3g02bGS<u!y+/g02cLS<v!sM-S<wO4Q!sw%<wO2n01!&]0$20101eQ;feQ2qQ;hQ<g!%A=/!$[`$1pQ7=!tn&x!$Rq%A!xj,1LO2Q<x!$9:A!$8HO!$8%D!$7b[7gQ!$7G/!$5>`!s+$!$%R/!uw=KQ!$4j$7zf7O2Q!$46pnQ:OQ!$3G&!%H_/8f9f<f@p+01e!$3GE!wxZ!#uR:y!$2<^8[!$2<_GQ!%TtF!$2z<!$1D]:I!$1+N!%Sr$]!$1+b!zRU1of3!$0j'5!$0j'7Q7{!s0%9!$0[';!$0[$!#4b$:M!$lX$!&0P/!s+;!{8S!$0W%l!$0T$!{8PO4!%3B'!#7&5tO2S<y!$nL%!#6|&y!u@,O2e!#5{%6u!#6t'Q!#6o+gO3Q!#6j0Q!#6e+gO3S<z!#6e+z!#6e5h!#6e$jQ<f!%3%0!#6e&4a!#6e%{!#6e-9qQ<!#w3%Q:WQ!#~,,;!#t]o!#}f,!$x3@~!zn2!#<NM:Z!w?%f1!yX6!#~=4;!#s[3!$n+&!xN6|O2S<|!xN2|!xN8~!xN7i!xN?iO3S<}!xN,}!xN6j!xN%mQ<e!#;e+3kO2S<~Q1pQ3d!xM%=0!#AQbI!#AQU!&>-&3jO2S=1O3S=!$l9'=3!$,jI=4!#A_&P!wF+f1!sz&5O2S=6!$,x5=7!$T-/eO3S=8!xG/S=9!v1c!$T4J!v'2!wV$:O3S=;!{<0S=<!$TBR!{?'3c!#CU&==!{B8!$TJ+!v$$>!{I2!{A6`O2S=?!w,&@O2S=A!{G&=?!t>/B!{J,;k!{J7l!{J?lO3S=C!{J+=C!{J6m!{J%qQ<d!{J$!tz-1|Q;nO2S=DO2S=EQ<i!#te%pQ!#V9$2S=FQ!&Is%2ciS=G!tW,1GQ=DO1S=H!$xi$5KO3S=IO2!#5O%!$&_olQ5uO7S=J!yJ,!$-'U!#K?1!yg%!ux%!u3$L!ya+MQ5xO!$uwJ5pQ5yO2S=N!v|05r!t&&OO2S=PQ5|!#680!%ed%!&;q%2S=Q!ym/Q2qQ=FQ=I!#g0f=K!uo$k!#g0B=F!#g$&!s+$Vg02diS=R!xd,=DQ3t!#P6l=M!#OSR=P!#O=D=S!tpc!&B]O=L!#4J&0O2S=TO3S=U!#<`\!&BQ'=O!sx&V!#<d9!$Hp1S=W!yC%g02f9S=Xg02fdS=!#j<'Q3t!#<V%!&_h&!t,$Zg02g>S=[!#e'%=YQ8F!$D&$gcS=\!se+!s]'!&A8%!%Yq'=]Q3tQ3!&AQ&!s|%^O<!zsa!%Zo$=T!zsDZ!zs'O4!zu%S=_Q1=!}C&=Dg02hES=`Q1<f!ti$aO2S=bQ4rQ=a!w/$DQ8GO2S=!%S\$!'@=$g02hoS=d!sm+Q!sh%!ug$eO2S=f!sh$eQ=cO2S=gO2S=hQ1oQ!s?+!t%%!v,%iO2O2S=jg02iVS=kQ=fQ=g!sR4Vf0!x{$3Q30O1S=lO2S=mO2g02j?S=nQ=fO1Q=[!w-$VQ4r!sY/!s4$!x0$nQ4rf1f0O2O1i2W1y!sH$W!sN%S=o!u,$e!wv&!uD%pQ=cQ=mg02j]S=qQ3V!s%31J!tn0!s18!sJ$!th$G!#u-$kC!s7%g02kfQ1J!td&4O2i2X1m!s]$Xi2Y1n!s1$YS=r!w2$D!tk'DO2Q8GQ=lg02lJS=s!#li&!s%$8FQ8F!tZ::s!sj&8F!'Br$!uu't!zm&=^O<S=uOBS=vO<O6f0O4Q=jQ4yQ4{Q50Q51Q!&dE$4sO2S=wQ!&d:'4s!#pn$2NQ4t!#Mj0S=x!&cU%!&c}$4s!&c}+!tP$BS=y!&cw/!sh0!sF$z!uU&!|O4B!$Bcv=LQ!%g0-!#R[AfQ8`Q=U!$@;5!#=%Vo!tIT!&M3'O7S={!#S{HS=|!{''o!#6\%66!#=5%}f1!x:$f1!};$}!}g&!%CV%!sU$5rf2!sJ%2Q5{!~$$>!#S65S>1f0!#3,%7O2S>!#Rk$f5O3S>!#M-%i2Z7!&i=$!%5#$Zi2[!s7&!sH%[i2\!s7&!#4}$\i2]!s7&5!s7$]i2^3Hx!#5K$^O2i2_2Hx!u_$_!{I%O8!$BC2Q!#c?$!uh$>4O2Q<r!uT%!#Cg&Q!#Cb1>4O1g02loS>5Q1{Q1n!sc$O1!#Cq%!#N\%!#Ep0;oO4!#FA4p!#FA>pO3S>6!#FA'>6!#FA5q!#FA$uQ<c!#FA6rO2S>!w6$8!#7P%!#PK$!#FI&!#Bf%>9!u`:7O1S>:!#FD,>;!#FD`!#E}w!u\$<O3S>=!#E}&>>!~6G!%k6/!#FOD!#FD5!tI$?O2S>@!w#$O!%hN212HQ!#F=4>9Q>;!#F=f><Q5BQ=K!#>HB>9!#F=0Q!#F8->7!#F8o>>!#F8R>@!#F8D>A!#F8~!#F83>=Q=TO3S>B!#F,e>?!#68$>C!#F,I>DQ!#C/->7Q=aO2S>E!#Bx+>7!#Bx$>F!#Bx,Q!#Bs'>7!#@K$>G!#A|%>FO2S>HO2S>IQ1oQ!s?+!sr%!tn%J!#7g$KQ=kQ>GQ>H!sM3=lO2S>LO2Q=nQ>G!#BO?!#B&'=pQ>FQ>LQ!#Ar^=rQ>7Q>7!#@G%>7!#A3&Q=uOBS>M!#@5'>K!#@5/=wQ=xQ=yQ!#>y~!#>y5>=!#=VS>B!#>y4!#=^K>!&>N&!#=^/rO2S>O!#=^/>!#MS%>PO2O2Q!#=E8QQ>!#c5-Z!s+$[!s+$\!s+$]!s+$^!#Di%!#<LC!tV$R!#Mz$>4!#9},!#9r;RO1Q!#<O$;n!sf$!#<OAs!#<O6t!#<O>tO3S>S!#<O+S!#<O5u!#<O$yQ<b!#<O6vO2S>TO2S>U!}+&!#<O0v!up&V!u[:TO1S>W!#<O-X!#<O~!#<OY!u\$YO3S>!&&h'>[!{dG!#<Od!tI$\O2S>]!w#$?!#<OIVQ>X!#<OgYQ5BQ><!#<OCV!#<O>T!#<Op[!#<OS]!#<OE^!#<O~!#<O4Z!#<O%_!#<Of\!#5%%`!#<OJa!#<O0T!#<O%!#XI,>T!#<O%c!#<O8T!#<O%d!#<O&cO2S>!s9$fQ1oQ!s?+!sr%!tn%!'<j$>hQ=kQ>dQ>e!sM3!#<O$i!#<O%d!#<OLcQ>i!#<OcTQ>T!#<O&T!#<O1j!#<O+h!#<O~!#<OLZ!#<OT_!#<O^kQ!#<O5vO2S>l!#<O0l!x\&m!#<O=n!#<Oq!tV$o!#<O%R!#<O-!#9r:o!#<O+!#6g$!#<OAw!#<O6x!#<O>xO3S>p!#<O+p!#<O5y!#<O$~Q<a!#<O6{O2S>qO2S>r!}+&!#<O0{!up&s!u[:qO1S>t!#<O-u!#<O~!#<OY!u\$vO3S>!#Z`&S>x!{dG!#<Od!tI$yO2S>z!w#$\!#<OIsQ>u!#<OgvQ5BQ>Y!#<OCs!#<O>q!#<Opx!#<OSz!#<OE{!#<O~!#<O4w!#<O%|!#<Ofy!#5%%}!#<OJ~!#<O0q!#<O$?0!#<O,q!#<O$?1!#<O8q!#<O$?2!#;g%?1O2S?3O2S?4Q1oQ!s?+!sr%!tn$?5O2O2S?6Q=kQ?2Q?3!sM3=lO2S?7!#<O$?2!#<OK?1Q?7!#<OcqQ>q!#<O&q!#<O0?8!#<O'?6!#<O~!#<OLw!#<OT|!#<O]?9Q!#<O5{O2S?:!#<O/?:!x\&;!#<O<?<!#<Oq!tV$=!#<O%o!#<O-!#9r9?=!#<O+v!sf$!#<OA|!#<O6}!#<O>}O3S?>!#<O'?>!#<O5~eQ2qQ<3Q<`!#<O5<!vf$?O2S?@!}+&!#<O/!$ZX$2S?A!u[:?O1S?B!#<O,?C!#<O~!#<OX!u\%DO3S?E!#<O&?F!{dG!#<Oc!tI%GO2S?H!w#$y!#<OH?AQ?C!#<Of?DQ5BQ>v!#<OB?A!#<O=??!#<Oo?F!#<OR?H!#<OD?I!#<O~!#<O3?E!#<O$?J!#<Oe?G!#5%%K!#<OI?L!#<O/??!#<O%M!#<O+??!#<O%N!#<O7??!#<O%O!#<O&NO2S?PO2S?QQ1oQ!s?+!sr%!tn%R!#<O$SQ=kQ?OQ?P!sM3!#<O$T!#<O%O!#<OLNQ?T!#<Ob??Q??!#<O%??!#<O1U!#<O+S!#<O~!#<OK?E!#<OS?J!#<O^!vo+!#<O,!#4O$W!#<O0W!x\&X!#<O=Y!#<Op!tV%Z!#<O$?=!#9},!#9r;Z!#<O+{!sf$!#<O@<1!#<O5<2!#<O=<2O3S?[!#<O+[!#<O4<3!#<O$6Q<_!#<O55iO2S?\O2S?]!}+&!#<O/!$oH$2S?^!u[:\O1S?_!#<O-`!#<O~!#<OR7]O3S?a!#<D'b!{YG!#<Dc!vt%cO2S?d!vt$G!#<DI^Q?`!#<Df7]Q5BQ?!&bUBQ?^!#<D>\!#<Dpb!#<DSd!#<DEe!#<D~!#<D4a!#<D%f!#<Dfc!#4v%g!#<DJh!#<D0\!#<D%i!#<D,\!#<D%j!#<D8\!#<D%k!#<D&jO2S?lO2S?mQ1oQ!s?+!sr%!tn%n!#<D$oQ=kQ?kQ?l!sM3!#<D$p!#<D%k!#<DLjQ?p!#<Dc\Q?\!#<D&\!#<D1q!#<D+o!#<D~!#<DLa!#<DTf!#<D^!$DJ&!#<D-!#4O$s!#<D0s!x\&t!#<D=u!#<Dp!tV%v!#<D%Z!#<D-!#9g:v!#<D'<0!sf$!#<DA4!#<D65!#<D>5O3S?!$w-+?!$w-5<6!#<D$:Q<^!#Qm67O2S?xO2S?y!}+&!#Qm07!up&z!u[:xO1S?{!#<D-|!#Qm~!#QmY!u\$}O3S?~!#<O&@0!{dG!#Qmd7O2S@1O2S@!yQ%c!#<OIzQ?|!#Qmg!&hc$]!#<OCz!#<O>x!#<Oo@0!#<OR@2!#<OD@3!#<O~!#<O4~!#<O$@4!#<Oe@!$X8%@5!#<OI@6!#<O0x!#<O$@7!#<O,x!#<O$@8!#<O8x!#<O$@9!#;g%@8O2S@:O2S@;Q1oQ!s?+!sr%!tn%<O2O2S@=Q=kQ@9Q@:!sM3=lO2S@>!#<O$@9!#<OK@8Q@>!#<OcxQ?x!#<O&x!#<O0@?!#<O'@=!#<O~!#<OL~!#<OS@4!#<O]@@Q!#Qm57O2S@A!#<O/@!+_X$S@B!#<O<@C!#Qmq!tV$D!#<O%v!#<O-!#9r9@D!#<O'5i!sf$!#<OA8!#<O69!#<O>9O3S@E!#<O'@E!#<O5:!#<O$>Q<]!#<O6;O2S@FO2S@G!}+&!#<O0;!up&H!u[:FO1S@I!#<O,@J!#<O~!#<OY!u\$!tl$!$n`'@M!{dG!#<Od!tI$NO2S@OQ1pQ@1!#<OH@HQ@J!#<Of@KQ5BQ?}!#<OB@H!#<O=@F!#<Op!$nsS@O!#<OEP!#<O~!#<O3@L!#<O%Q!#<OfN!#5%%R!#<OJS!#<O/@F!#<O%T!#<O+@F!#<O%U!#<O7@F!#<O%V!#<O&UO2S@WO2S@XQ1oQ!s?+!sr%!tn%Y!#<O$ZQ=kQ@VQ@W!sM3!#<O$[!#<O%V!#<OLUQ@[!#<Ob@FQ@F!#<O%@F!#<O1\!#<O+Z!#<O~!#<OK@!$g\T@Q!#<O^]Q!#<O5;O2S@^!#<O0^!x\&_!#<O=`!#<Oq!tV$a!#<O$@!$b`-!#9r;a!#Qx+7!sf$!#<OA<!#<O6=!#<O>=O3S@b!#<O+b!#<O5>!#<O$BQ<\!#<O6?O2S@cO2S@d!}+&!#<O0?!up&e!u[:cO1S@f!#<O-g!#<O~!#<OY!u\$hO3S@i!#<O'j!{dG!#<Od!tI$kO2S@l!w#$N!#<OIeQ@g!#<OghQ5BQ@!$e2C@e!#<O>c!#<Opj!#<OSl!#<OEm!#<O~!#<O4i!#<O%n!#<Ofk!#5%%o!#<OJp!#<O0c!#<O%q!#<O,c!#<O%r!#<O8c!#<O%s!#<O&rO2S@tO2S@uQ1oQ!s?+!sr%!tn%v!#<O$wQ=kQ@sQ@t!sM3!#<O$x!#<O%s!#<OLrQ@x!#<OccQ@c!#<O&c!#<O1y!#<O+w!#<O~!#<OLi!#<OTn!#<O^!uU'!#<O/?O2S@{!#<O0{!x\&|!#<O=}!#<Oq!tV$~!#<O%a!#<O-!#9r:~!#<O+;!sf$!#<OA@!#<O6A!#<O>AO3SA0!#<O'A0!#<O5B!#<O$EQ<[!#|g6bO2SA1O2SA!uP%c!#|g1b!up%A3!u[9A1O1SA4!#<O,A5!#<O~!#<OX!u\%6O3SA7!#<O&A8!{dG!#|rd!tI$9O2SA:!w#$k!#<OHA3QA5!#<OfA6Q5BQ@h!#<OBA3!#<O=A1!#<OoA8!#<ORA:!#<ODA;!#<O~!#<O3A7!#<O$A<!#<OeA9!#5%$A=!#<OIA>!#<O/A1!#<O$A?!#<O+A1!#<O$A@!#<O7A1!#<O$AA!#;g%A@O2SABO2SACQ1oQ!s?+!sr%!tn%DO2O2SAEQ=kQAAQAB!sM3=lO2SAF!#<O$AA!#<OKA@QAF!#<ObA1QA!%Cf&A1!#<O0AG!#<O'AE!#<O~!#<OKA7!#<OSA<!#<O]AHQ!#<O4!#4O$I!#<O/A!,@@$SAJ!#<O<AK!#|rq!tV$L!#<O%~!#9},!#9r;L!#<O+?!sf$!#<OAC!#<O6D!#<O>DO3SAM!#<O+M!#<O5E!#<O$IQ<Z!#Qx6FO2SANO2SAO!}+&!#Qx0F!up&P!u[:NO1SAQ!#<O-R!#Qx~!#QxY!u\$SO3SA!%L^&SAU!{dG!#Qxd!tI$VO2SAW!w#$9!#<OIPQAR!#<OgSQ5BQA6!#<OCP!#<O>N!#<OpU!#<OSW!#<OEX!#<O~!#<O4T!#<O%Y!#<Of!%U-%AZ!#<OJ[!#<O0N!#<O%\!#<O,N!#<O%]!#<O8N!#<O%^!#<O&]O2SA_O2SA`Q1oQ!s?+!sr%!tn%a!#<O$bQ=kQA^QA_!sM3!#<O$c!#<O%^!#<OL]QAc!#<OcNQAN!#<O&N!#<O1d!#<O+b!#<O~!#<OLT!#<OTY!#<O^eQ!#Qx5FO2SAf!#<O0f!x\&g!#<O=h!#Qxq!tV$i!#<O$AL!#<O-!#9r:i!#|r+b!sf$!#<OAG!#<O6H!#<O>HO3SAj!#<O+j!#<O5I!#<O$MQ<Y!#<O6JO2SAkO2SAl!}+&!#<O0J!up&m!u[:kO1SAn!#<O-o!#<O~!#<OY!u\$pO3SAq!#<O'r!{dG!#<Od!tI$sO2SAt!w#$V!#<OImQAo!#<OgpQ5BQAS!#<OCm!#<O>k!#<Opr!#<OSt!#<OEu!#<O~!#<O4q!#<O%v!#<Of!$HF%Aw!#<OJx!#<O0k!#<O%y!#<O,k!#<O%z!#<O8k!#<O%{!#<O&zO2SA|O2SA}Q1oQ!s?+!sr%!tn%~O2O2SB0Q=kQA{QA|!sM3=lO2SB1!#<O%{!#<OLzQB1!#<OckQAk!#<O&k!#<O0B2!#<O'B0!#<O~!#<OLq!#<OTv!#<O]B3Q!#<O5JO2SB4!#<O/B4!x\%B5!#<O<B6!#<Oq!tV$!+#2%Ai!#<O-!#9r9B7!#Qx+F!sf$!#<OAK!#<O6L!#<O>LO3SB8!#<O'B8!#<O5M!#<O$PQ<X!#<O%!&M0$Ak!#<90!&P0$2SB!%Ot97>O1SB!%bh-B!%bh~!sH$<k!z`G!#;KW<m!u{$s!#;5HB9QB!%adg7oQ5BQAp!#;5BB!%ad>7>Q3tQ<n!#9F~!#9F3<j!#9F$B!#d@f<!%B~%B!#d@JB!#d@07>!#9F$B!#d@,7>!#9F$B!#d@87>!#9F$B!#cX&B@O2SBBO2SBCQ1oQB!#cq,7>!tn&!#d@$BEQ=kQBAQBB!sM3!#9F$!#d@%B!#d@LB@QB!#d@c7>Q7>!#9F%7>!#9F1!#d@+B!#d@~!#d@L<j!#9FSB!#d@^B!#d@62~O2SB!#d@0B!#d@%B!#d@=B!#d@e!&Y\$B!%]8-!#6l:<p!#93+J!+<n$!#93@N!#936O!#93>OO3SBL!#93+L!#935P!#93$SQ<W!#93&!&Dj$n!#930!&a\$2SBM!uE93kO1SBN!+-d$!#93$O!#93`!+a;-!zJ9=3!#5,F!&BZ+!u6$PO3SBQ!#9LU!&ML$5_O2SBRQ1oQ=6!z3%f1!t%&S!#9a5f0!&BZ+2SBT!#5J-Q2qQBMQBO!&;kg1Q5BQBP!#9nCM!#9n=!-fv$!&GC~!&GC5=2Q8VO3SB!&9lVSBV!#9q&!&G8%Q=5Q36O!&OR:SBWQ!&G%0!wD&=XQ!&9b-]O!&9b06O2SBXQ!&9]3Q!&9X5=]Q3]Q36!#7_%!sb%Y!&9Hh8V!xPDXf!&9H2BZ!#<H+3!#Nh%B[!#<H+3kQ99O2SB\!#<H&D!#<H-3!#Nh%B]!#<H&\O2SB^O2SB_Q1oQ!s?+!sr%!ug%`!#<H$aQ=kQB]QB^!sM4!#;?,6O1SBbO2SB!#dI%B]!#<XL\QB!#dIc3kQ3!#Nx&3kO2Q99QBbQ!&7WM=t!xd&BYO<SBdOBSBe!#=9+a!#=9~!#=9K=2!#=9T!&6'jD!tI0SBf!tLG5!+ui&O7SBg!#>WJhQ!#>W0f0!&R'$Bi!#>V0i!zj$!#;-+f1!&6%,!#l:$Bj!#>k6kf0Q>2p,1Sf5O3SBl!#3X,!#>xV!&Sg/mO2SBm!#?'-!#<d9=@!#?''3m!uX$!#?'AQ!#?'6R!#?'>RO3SBn!#?'+n!#?'5S!#?'$VQ!'Z+$!#S_'3nO2Q=0!#?'+m!&XO$Bo!#?'9nO1SBp!#?'-q!#?'~!zqEAQ5BQB!$V6&SBrQ=<!#>mH!#>b$!u~%BSO2SBsQ==!#Q>1!#>N5oQBq!#>NfBPQ5BQ=:!#8|Co!#>N>nQ3]!#>Kb!&as+B!#eMISBt!#=k&PQBs!#=[6uQ!&``0!#@@~!#@@3BQ!#@@%!#ePVSBw!#@@2BS!#@@@x!#@@2!#=f/n!#=f%!#eP,3n!#=f%z!#=f8n!#=f%!#dh&BzO2SB|O2SB}Q1oQB!#e%,3n!#=f%!#eP$C0Q=kQB{QB|!sM3BbO2SC!#eP%B!#ePLBzQC!#ePc3nQ3n!#=V&n!#=V'BdOBSC!#eP+C!#eP~!#ePL!#KH$!#<uP!#eP5!#;WKC!#eP2f0!#9]$C!#eO0C4!#;W+!#;?7C5Q!#;2c!#5k%mO2Q=!/-#%!#8`:Bm!#;#+c!u$$!#;#AT!#;#6U!#;#>UO3SC!&I9+C!&I95<Ve!'gDKg02mO!t902VQ9N!t<%O2SC7Q;eQ2VQC7Q;g!s/'i!s/'l!s/'p!s/'t!s/'x!s/'}!s/&<2!s/'5!s/'9!s/'=!s/'A!s/'D!s/'H!s/'L!s/'O!s/'R!s/'UQ2lQC7!,?%JSC8O4SC9eQC9g02nYp,2fxQ1Pg02ofSC:Q!,oa>sO1SC;O1!s$1SC<Q2VQ2TQ2nQ2lQ2TO1O3SC!uP$2;Q9OO1Q8<Q9OQ6z!+|>$!s<2|!s<771!s<83!+|[$!s<&!+D1,C>Q9RQ;;QC8p+02KQ6<Q6=!'J?$Q2D!-Ez-g031?Q75Q2GO1SC?Q2V!tV$G!#P+$!s4,!,l1%1SC@!s<'v!sE-\!sS0]!s4,F!s%$zg032IQ73Q1!&yq$75Q1NO1SCA!uQ%!s_&r!sm0s!s40tO1SCB!s7'`!s/&73!s8't!s8'!s['75Q1BQ9VO1SCCO!s<-2N!tn0`Q75Q3Z!-$_$!s<2c!s<2zQ!u$/z!sz-!/x=%!t#5j!t#71!0#j4u!y`1D!s]/GQ6UO1SCE!s7-!uN$F!s7-WO1SCG!s7-XO1SCH!s7-YO1SCI!s7-ZO1SCJ!s7-[!w9/6!xD06]!s40^!,}?$!z9$3!s$aSCKQ2Vg033RSCLg034YSCM!'BN&]!vd$_O1!'P[$CLQ!sB&j!sB&2N!sB2vQ2~Q3tQCJ!s=2<J!s=$I!s=3F!s=$H!s=25b!s=$G!sT3?!s=$F!s=3;!s=$E!s=37Q!,xj%T!tt45i!sB'S!sB4<0!sB'R!sB4;{!sB'Q!sB5v!sB'H!sB5r!tq$B!s=3n!s=$@O4Q2lQCL!x?CSCNQC;Q!'U/$!'ng'!'nV'!'nE'!'n4'!'m{'!'mj'!'mY'!'mH'!'m7'!'l~'!'lm'!'l\'!'lK'!'l:'!'l%'!'kp'!'k_'!'kN'!'k=';9!s/&!'Xj/n!'WJ5!'Xj&!sB7S!s=9\!s=9]!s=9q!s=9r!s=9s!s=9t!s=86H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9!x$96!wd96T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9!yl96!yl96^!s=%!'sIL!s$cQ2VQ;dQ6w!s/'u!s/'~!s/&;k!s/'o!s/'s!s/'!s\';|!s/&<1!s/'4!s/'8!s/'<!s/'@!s/'C!s/'G!s/'K!s/'N!s/'Q!s/'TQ2lQ;d!#51DOO!uR-!#G&$;dO2SCPQ!'Ub$!uT%6w!wF%!s=0u!s=&lQC!+o_%QCO!sn&!s%&OQ3VO2SCQQ:sO2SCRQ9OO2SCSQ9QQ!s4$!s/$!xA$9Q!sV%!-2_$O4!#\R$73!tH&!sYDNO!$oL%71!sYHtQ2a!sY'6|!sYK!t4+6z!ur&!04]-9SCTQ9CQ4GQ9Ng035`SCUQ54!+x2$2SCV!s}$!s9+Q!sU$O4SCWO2Q1?QCVg036jQ1PQC:QC<Q5KQC=QC>g037lQ2D!#Fi$g0399SCX!td$<O2QC8O5Q!+yB&8QCWO3dQ5Lg039YSCYQ1!/@$%6f1O!-yG$?Q16f2O1f!'r0$!,$@$=`f3f2O2!s/%1O2O3SCZ!#Ps$!sI,!+:[$!s/$0O2!sc%16f3O1!sA$!-fC%SC[QCZ!sB&4O1!t$$!sB&g03:7f2!tJ%f0n20!#O6&12!s-%0i2`2b!#QX$`i2a2b!-Yl$!-_y$YSC\Q!uM4C[pB112`!s+$a!s+$YSC]f0Q1<Q2EQ1GQ2DO1SC^!#W+%2D!w<%!uM$!sK%!uO$Q1<QC^O2O3dO4i2b1HpB212bf4f3!u+&!/rw,1og03:[SC_!'n^%L!'s6-C`g03;aQCTO1SCa!w3%oQ2S!#SU%!0@;$3<fg03=oQ9Rg03?8O2QCaO2O2Q2nO3SCbQ!+}?&!wD%SCc!+}K%Nf!-jW3!t`%@<SCd!#RE+C`QCTO4!-l34L!-l32!/kY%0Q!+|`$!u7$AA!u7&eO2O1g03BDSCfQC`!s`%g03CL!sH&gO3!so$!#UV$!#Vc%!u@$!vO,Q!vJ+M!vJ0hQ!v@0!um+!ud+O!ud8Q!u_0h!u_:M!u_ChQ!uU%QCfQCh!su'!uF9!-p0IO!tB1SCi!-p3?O!#Yb$!-p3:Q!xi%jO!-p6L!w52O!w50k!w5=!t33!w+4k!w+/Ci!vl5k!vl/k!vl;!tl0P!tl0lQCaf1!tl5!v,+R!x{Fl!x{:P!x{:1!u5'l!u5/l!u59!xsJS!xs3m!xs@S!xsAU!xs%n!xsN!w#+R!'|$-Caf3!v|51@f6f1O2Q!t03!vy3!sx%S!wy0o!y'0m!vt+4!vt'o!vt/o!vt:!t`57!t`$!uv%V!xdE!ti%T!ti0p!xw:T!xw:5!u%'p!u%/p!u%7!xuJ!08W1SCq!xu@W!xuA!08`S!vp19!vp-X!vpKW!vp0r!x[0q!vX+8!vX'r!vX/r!vX8!t58X!t50s!x#:X!x#:9!tM's!tM/s!tM5!w}J!0;_1SCt!w}@[!w}A!0;hR!v<5Z!}z0!wH-t!uy+<Q!,<&-[!vm0u!v4/u!v47!uw3\!uw3v!t7+=Q1G!#dz%wg03DPSCxQ!s%L!s{&=Hg03ESSCyQ3t!#B\%!vK%\!0V-,3O!0V%%Cz!vM&3Q>:Q!s[=30!sV&{!sV,W!sV82Y!sH,t!sH9e!sH+?B!sH9g!sH,_!sH9j!sH,{!sH9k!sH+@IQ!v,@4:!v,+|!s[,f!s[A3!0Ye'C!+5|&3QA4!s[>4`!sV&~!sV,Q!t3A11Q1RO!t8+D0!s`,n!uJB7!s[+1!s[+B:!t=D2\!t=-2!s`,N!s`$]!,<1$D3O3QBp!s9&3_O2SD4!{[+SD5!#zK'!|\&!{K2!|\+\!|\/D6QC?!|\'D6!|\'N!|\>]!#4e9>QCwQ!|LX!v?6]Q!|4C]Q!{~C]!{~D]!{~D]!{~D]!{~D]!{~D]Q!{kC]Q!{XC]Q!{JC]Q!{2C]Q!zwC]Q!z_1!zT'!zI-!#8h$ef0O1QD5QC\Q!#Qx'HQCw!#Qp&G!#Qp2H!#Qp+wO!#Qp$!#Qk$!#>2&A!sM$GQ!0yv%<!sj$dO3QCwO3!-t2%CwQ1=!zr5_!zr:@f0!zql_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqG012Lf1Q2Hf0O6!yV5^!yV:?!{:$!yWj^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWF+02EQ1ig03FPSD7Q!/[hIHL!+WS$p!0%?zQ=D!uH6`!z$+f0OJQ=E!$IO&DQ8FQCXQ2<!s\6a!s\&SD8O2SD9O2SD!/rR$5c!,B_'23Q=DO2SD;!szHb!tX+SD<O2O1O2!,Cn$!sw,5!sw&=!swHc!sw->!sw%!1%O/!0dJ&!slAd!sl-!%^U$!/a-K!~CBe!~C-SD@Q1hO;!#Mb'!s+8f0Q=SQ=EeQ4WQ:sQ3tQ:s!v&/!'eQ$SDA!$B{%012YSDBQ=WQ1pQ=!%^n$eSDCQD:g03G^SDDQ3tQ!x5%EO6!t#021Q!x&%DA!wP'!sy%!$LR+!$?iW!-fY\!-'FO!-%_,SD!+@`+!tL]!$Gu$8zQ=KO3SDG!tZH!s[%DGQ=T!-Mc$!-'F/!$AEF!w-'!,Ly$^!-&b$1p!'lK%2SDH!sB'!$s~$q!'_i$DI!sM$Q1JQD!$mg$f!'&5$!#T]+!$A]%!'{c'1Sp+02NO!+5N0!xu+=c!xu'SDJeQ!s&$:Q!yM8!}X$DA!|~0!yR6!yU6!+ADD!-3SWlQ5!-u+/jO7SDK!y'`!sz%!xN%7T!y'&L!y'OL!y']!s+$!-kv,!-/o%C!-jw$1p!#t~%2SDM!-+}'!$[u$SD!%?t${f3!+,M$DO!yG&P!yG,P!yG@!s+$N!+&2+PBL!0j|++02M!#H~%!yX/=!#40%!y$/!yV9!#7=-f0O!'r-$12Yg03HoSDQ!0u#$|Q1n!'yC$p+02T!$YmH!wZ@oQ5BQ!+,n'!$pqEpQ66Q=}!v@$!/=M:!tfe!+$m%!/?LMpQ=~Q67!tf@O8!w-/GO3!wR+O5!#:~WD9O3Q1hO;Q!#A&X!ss1<O3!#A5r>7!#?[8!#Gm%f0OJQ!'o;$!'d:%!#?@?!'tG$DRO2SDSO2SDT!#A55>7O2SDU!szHd!tX+SDV!#A5:!sw%W!swHe!sw-X!#A5=!slAf!sl-Y!#A5S!#A8Ag!#LUCg!#LU,SDZ!#AZH>AQ>8!#AZ6!ua$!#AZ&[!#AZ/\Q>DQ1pQ>F!#AZ&]QDTQ!#AU%!xU$^!#;-5!xJ$D[!#AUo!#@:p><O3SD_!#:5N_!#@:c!#?y5rO2SD`!#9X+`!#?yNP!#?y5!'dM$F!#?y+aeQ!s&$TQ!wq8!|D$D[!#?yw!#?0p!wy%b!wyOb!#?0l!#>o'!#>f$DO!x&&c!x&,c!#>\_O!#>\5W!}2&!#>\1!x96!#4d-!#>\-Q!#>W/>7!#>W%V!#>Wj!'~H'!#>WJ>O!#>W~3VQ!'y?%!#>WO>P!#>WL!'x^$3!wM+!#>WO!#=e0>!#8-$DS!#>bc!s~1?!s~&V!#>muT!#=;7!#_:&!#>m$!#=q'T!#<x@!s\%SDdO2SDeO2SDf!#>m6TO2SDg!szHf!tX+SDh!#>m;!sw$i!swHg!sw-j!#>m>!sl@h!sl-k!#>mV!#>pAi!#>pCi!#dGCi!#dG,SDl!#?:I^Q>U!#?:7T!#?:,m!#?:/nQ>a!}'$!#Yn'oQDf!#?:&!xz$p!#:G5!xo$Dm!#?:~!#?:bYO3SDq!#:?Nq!#?:vvO2SDr!#:6+r!#?:NR!#?:5!wA$>!#X5,seQ!s&$fQ!wq8!|i$Dm!#?:~!#?:j!wy$t!wyOt!#?:~!x&%u!x&,u!#?:_Q!#?:5i!}2&!#?:1!x96!#51-!#?:=T!#?:%X!#?:kZ!#?:Rl!#?:~3VQ!'|&%!#?:Pm!#?:MT!#?:&!wM%!#?:RQD@Q>:QDX!#8'$De!#?7f!#9jAf!#9j1DY!tK&h!#?\uq!#>&8!#wN%!#?\$r!#9q&q!#=gA!s\$SD!|y$wO2SDx!#?\6qO2SDy!szHh!tX+SDz!#?\;!sw${!swHi!sw-|!#?\>!sl@j!sl-}!#?\Y!xsBk!#?_Ck!#?_Ck!#}$Ck!#}$,SD~!#@%I{Q>r!#@%7q!#@%+E0!#@%-E1Q>~Q1pQ?!&=8$eSE2QDx!#@%&vO2SE3!#;65!y<$E0!#@%~!#@%bvO3SE4!#;-ME4!#@%v{O2SE5!#:}'E5!#@%NT!#@%5!'?{$1!#@%'E6eQE6eQDxQ!wq8!}6$E0!#@%~!#@%j!wy$7!wyO7!#@%~!x&%8!x&,8!#@%_S!#@%5{!}2&!#@%1!x96!#5V-!#@%=q!#@%%Z!#@%kw!#@%Q?:!#@%~3VQ!+#\%!tfP?;!#@%Mq!#@%&!wM%!#@%TZQ>WQDj!#8'$Dw!#@%i!#:7Ah!#:7Ch!#:71Dk!tp&z!#@Nt??!#>t8!$8T%f0OJQ!'xe$!'md%!#>Y?!+@&$E9O2SE:O2SE;!#@N5??O2SE<!szHj!tX+SE=!#@N:!sw%>!swHk!sw-?!#@N=!slAl!sl-@!#@N\!y@Bm!y@Dm!#@QCm!#@QCm!$>SCm!$>S,SEA!#@sH?IQ?@!#@s6!vx$!#@s&B!#@s/CQ?L!~d$N!#@s&DQE;!#@s%!yl%!$-:5!ya%EB!#@s~!#@sa?DO3SEF!#;xNF!#@su<0O2SEG!#;o+G!#@sNV!#@s4!wA%?N!#@s+HeQ!s&$;Q!wq8!}[$EB!#@s~!#@si!wy%I!wyOI!#@s~!x&%J!x&,J!#@s_U!#@s4!wc%?N!#@s1!x97!#5{-!#@s<??!#@s%\!#@sj!+11'!#@sKW!#@s~3VQ!++$%!#@sPX!#@sL!+'G$3!wM+!#@sTlQ>tQD|!#8'$E:!#@sl!#:\Aj!#:\Cj!#:\Cj!#:\1D}!u=&=!#A@u\!tO9!$RL%!#A@$]!#:c&\!#?KA!s\$SEKO2SELO2SEM!#A@6\O2SEN!szHl!tX+SEO!#A@;!sw$P!swHm!sw-Q!#A@>!sl@n!sl-R!#A@_!yeBo!yeDo!yeDo!#ACCo!#ACCo!$XpCo!$Xp,SES!#AeIeQ?]!#Ae7\!#Ae,T!#Ae/UQ?hQ1pQ?j!#Ae&VQEM!#Ae&!z9$W!#<r5!z-$ET!#Ae~!#Aea7]O3SEX!#<jNX!#Aeu5iO2SEY!#<a+Y!#AeNX!#Ae5!wA$?j!#Ae+ZeQ!s&$MQ!wq8!~$$ET!#Ae~!#Aei!wy%[!wyO[!#Ae~!x&%\!x&,\!#Ae_W!#Ae5P!}2&!#Ae1!x96!#6H-!#Ae=\!#Ae%^!#Aeka!#AeRs!#Ae~3VQ!+1I%!#AePt!#AeM\!#Ae&!wM%!#AeT~Q?BQE?!#8'$EL!#Aeo!#;%Al!#;%Cl!#;%Cl!#;%Cl!#;%1E@!ub&O!#B2ux!tO9!$m6%!#B2$!#tx&?x!#@=A!-Dr$E]O2SE^O2SE_!#B26xO2SE`!szHn!tX+SEa!#B2;!sw$b!swHo!sw-c!#B2>!sl?30!sl-d!#B2b!z2A31!z2C31!z2C31!z2C31!#B5B31!#B5B31!$t#B31!$t#,SEe!#BWH@3Q?y!#BW7x!#BW,f!#BW/gQ@6Q1pQ@8!#BW&hQE_!#BW&!z^$i!#=d5!zS$Ef!#]>~!#]>b}O3SEj!#=\Nj!#]>v7O2SEk!#=S+k!#BWNZ!#BW5!wA$@8!#BW+leQ!s&$_Q!wq8!~M$Ef!#]>~!#]>j!wy$m!wyOm!#]>~!x&%n!x&,n!#BW_Y!#BW5b!}2&!#BW1!x96!#6m-!#BW=x!#BW%`!#BWk~!#BWQ@A!#BW~3VQ!+7Q%!#BWO@B!#BWMx!#BW&!wM%!#BWSEAQ?_QEQ!#8'$E^!#BWr!#BZAn!#BZCn!#BZCn!#BZCn!#V]Cn!#;N1ER!v/&a!#B|t@F!u]9!%0j%f0OJQ!+1q$!'~p%!#A/>!s\%SEoO2SEpO2SEq!#B|5@FO2SEr!szG30!tX+SEs!#B|:!sw%t!swH1!sw-u!#B|=!slA2!sl-v!#B|e!#C#A3!#C#C3!#C#C3!#C#C3!#C#C3!#C#C3!#C#C3!%8$B33!%8$,SEw!#CIIPQ@G!#CI6!x7$!#CI&x!#CI/yQ@SQ1pQ@U!#CI&zQEq!#CI&!{'${!#>V5!zx$Ex!#CI~!#CIa@KO3SE|!#>NN|!#CIv;O2SE}!#>E+}!#CIN\!#CI5!wA$@U!#CI+~eQ!s&$qQ!wq8!~r$Ex!#CI~!#CIi!wy$F0!wyNF0!#CI~!x&$F1!x&+F1!#CI_[!#CI5t!}2&!#CI1!x96!#7:-!#CI<@F!#CI%b!#CIj@!%+FR@^!#CI~3VQ!+>K%!#CIP_!#CIL!+=j$3!wM+!#CITSQ?{QEc!#8'$Ep!#CIu!#;sA0!#;sC0!#;sC0!#;sC0!#;sC0!#;sC0!#;s1Ed!vT&s!#Cnuc!v#9!%M8%!#Cn$d!#;z&c!#AyA!s\$SF!s'$3O2SF4!#Cn6cO2SF5!szH2!tX+SF6!#Cn;!sw$7!swH3!sw-8!#Cn>!sl@4!sl-9!#Cnh!z|B5!z|D5!z|D5!z|D5!z|D5!z|D5!#CqC5!#CqC5!%TsB35!%Ts,SF:!#D;ImQ@d!#D;7c!#D;+F;!#D;-F<Q@pQ1pQ@r!#D;%F=QF4!#D;%!{P%>!#?H4!{E%F;!#D;~!#D;bhO3SF?!#?@N?!#D;v?O2SF@!#?7+@!#D;N^!#D;4!wA%@r!#D;'FAeQ!s&$4Q!wq87!wq%!#D;~!#D;j!wy$B!wyOB!#D;~!x&%C!x&,C!#D;_]!#D;4!wc%@r!#D;1!x97!#7_-!#D;=c!#D;%d!#D;ki!#D;R{!#D;~3VQ!+F7%!#D;P|!#D;Mc!#D;%!wM&!#D;TeQ@IQEu!#8'$F3!#D;x!#<@A2!#<@C2!#<@C2!#<@C2!#<@C2!#<@C2!#<@C2!#<@1Ev!vy&6!#D`tA1!vI9!%jP%f0OJQA!~p'A1!#BkA!&|H$FDO2SFEO2SFF!#D`5A1O2SFG!szH4!tX+SFH!#D`:!sw%I!swH5!sw-J!#D`=!slA6!sl-K!#D`k!{IB7!{ID7!{ID7!{ID7!{ID7!{ID7!{ID7!#DcC7!#DcC7!%rXB37!%rX,SFL!#E,HA;QA2!#E,6!y%$!#E,&M!#E,/NQA>Q1pQA@!#E,&OQFF!#E,&!{u$P!#@:5!{j$FM!#E,~!#E,aA6O3SFQ!#@2NQ!$B>vbO2SFR!#@%+R!#E,N`!#E,5!wA$A@!#E,+SeQ!s&$FQ!wq8I!wq%!#E,~!#E,i!wy%T!wyOT!$B>~!x&%U!x&,U!#E,__!#E,5I!}2&!#E,1!x96!#8+-!#E,<A1!#E,%f!#E,j!+Sv'!#E,JAI!#E,~3VQ!+Nm%!#E,OAJ!#E,L!+N4$3!wM+!#E,TwQ@fQF8!#8'$FE!#E,{!#<eA4!#<eC4!#<eC4!#<eC4!#<eC4!#<eC4!#<eC4!#<eC4!#<e1F9!wF&H!#ERuN!tO8!&0Z&!#ER$O!#<l&N!#C]@!s\%SFVO2SFWO2SFX!#ER6NO2SFY!szH6!tX+SFZ!#ER;!sw$[!swH7!sw-\!#ER>!sl@8!sl-]!#ERn!{nB9!{nD9!{nD9!{nD9!{nD9!{nD9!{nD9!{nD9!#EUC9!#EUC9!&9/B39!&9/,SF^!#EwIXQAO!#Ew7N!#Ew,_!#Ew/`QA!zb$A]!#Ew&aQFX!#Ew&!|B$b!#A+5!|7$F_!#Ew~!#EwbSO3SFc!#@|Nc!#c~vFO2SFd!#@s+d!#EwNb!#Ew5!wA$A]!#Ew+eeQ!s&$XQ!wq8!xM$F_!#Ew~!#Ewj!wy$f!wyOf!#c~~!x&%!/GK+Fg!#Ew_a!#Ew5!}2'!#Ew1!x96!#8Q-!#Ew=N!#Ew%h!#EwkT!#EwRf!#Ew~3VQ!+X=%!#EwPg!#EwMN!#Ew&!wM%!#EwSF:QA4QFJ!#8'$FW!#Ew~!#=2A6!#=2C6!#=2C6!#=2C6!#=2C6!#=2C6!#=2C6!#=2C6!#=2C6!#=21FK!wk&Z!#FDuk!tO8!&OV&!#FD$l!#=9&k!#DOA!s\$SFhO2SFiO2SFj!#FD6kO2SFk!szH8!tX+SFl!#FD;!sw$m!swH9!sw-n!#FD>!sl@:!sl-o!#FDq!|;B;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!#FGC;!#FGC;!&XPB3;!&XP,SFp!#FiIuQAl!#Fi7k!#Fi,q!#Fi/rQAxQ1pQAz!#Fi&sQFj!#Fi&!|g$t!#Av5!|\$Fq!#Fi~!#FibpO3SFu!#AnNu!#FivJO2SFv!#Ae+v!#FiNd!#Fi5!wA$Az!#Fi+weQ!s&$jQ!wq8m!wq%!#Fi~!#Fij!wy$x!wyOx!#Fi~!x&%y!x&,y!#Fi_c!#Fi5!+P;$z!#Fi2!x96!#8v-!#Fi=k!#Fi%j!#Fikq!#FiQB4!#Fi~3VQ!+bW%!#FiOB5!#FiMk!#Fi&!wM%!#FiTLQAQQF\!#8'$Fi!#Fi~!#=WD8!#=WC8!#=WC8!#=WC8!#=WC8!#=WC8!#=WC8!#=WC8!#=WC8!#=WC8!#=W1F]!x8&l!#G6t7>!tO8!&oD&f0OJ!+_>%!+W0%!#EA?!sZ$SFzO2SF{O2SF|!#G657>O2SF}!szH:!tX+SF~!#G6:!sw$G0!swH;!sw,G1!#G6=!slA<!ua'G!s'$3O2SG4!#G<r!|fB=!|f+SG5!|i;=!|i+SG6!|l;=!|l+SG7!|o;=!|o+SG8!|r;=!%d-+G9!|u;=!%J9+G:!|x;=!%/R+G;!|{;=!$ky+G<!|~;=!$OV+G=!}%;=!$2A+G>!#G]:=!#l:+G?!#G`:=!#MA+G@!&y593=!zD-A!#7E%!#H,C<nQ<h!#H,6!zj$!#H,%G!%dh/GCQB>Q1pQB!$-i&GDQF|!#H,&zO2SG!%_u5!}S%G!%dh~!%dhY9!$d|N90!#Gwu2~O2SGF!#Bs'GF!#GwNf!#Gw5!w3$B!$-[+GGeQGGeQF|Q!wc7!#5?$G!%dZ~!%dZa!2\eI!#HF%p!#Gi~!wt%H!wt,H!#Gi_e!#Gi4!wU%B!$-M3!x'6!#9Q-!#Gi<7>!#Gi%l!#Gij!0BE'!#GiK!$-M~Q3VQB!$-MUB!$-MM!+pA$3!wM+!#GiT^QAnQFn!#7g$F{!#7J%g03J?!#GkO3HFS!#GqO!#>4A:!#GtC:!#GtC:!#GtC:!#GtC:!#GtC:!#GtC:!#GtC:!#GtC:!#GtC:!#^MC:!#^M1Fo!xe&~O3SGI!#HAr3kQ2Nf0!|Te=2Q65Q!02}'!|TF!}3%iQBiO3!|W,1S!|V2L!|<OGI!':_'!5>i,!vS42N!vLXO<!}+$KP!}+dFpQB:QG1!'<_+SGJ!tukQ3nQ3_!xCgBQQ65!+Yr+!xCKC4QC4!xCnJ!'?t'!xCB3_!x<ULaSGK!'bEE3>!3d:L3!2$$%!'bB93@f1O!'bBIf]QGK!td>=!'I09^Q2!5=L&!tu0Mf^Q2N!+Ce'3!u+/!54d81@f`f1O!'hZ%3!54mE!#9QIQ!#9WC<!#9W%SGLO2SGMO3SGN!#9`8<!#9`%SGOO2SGPO3SGQ!#9i8<!#9i%SGRO2SGSO3SGT!#9r8<!#9r%SGUO2SGVO3SGW!#9{8<!#9{%SGXO2SGYO3SGZ!#:+8<!#:+%SG[O2SG\O3SG]!#:58<!%\@&G^O2SG_O3SG`!#:>8<!%@m&GaO2SGbO3SGc!#:G8<!$|P&GdO2SGeO3SGf!#:P8<!$_A&GgO2SGhO3SGi!#:Y8<!$A@&GjO2SGkO3SGl!#QO8<!#zM&GmO2SGnO3SGoQB:QG3O3SGp!#5l+q!~Z'SGrQ2q!{g5<!{g:]Q2HQGr!{h/JQGr!s9$KO3SGs!{v&]!{v0SGt!{y%QGr!t,$O2SGuQ1oQ1~QGrQ!5Ew&Gv!|33_!|3->!|35SGwO2SGxO2SGyO2SGzO2fMQ2qQGsQGzQ2q!#5jK!u9%;!tv$rQGrO1SG!51y$sQ2t!u[%O3SG|QGvO2SG}!'sf$qQG{QG}g03M;Q4>!vS&!u]$2^g03NNSG!5#=&GqQ3nQD4Q!s8,pQ3kQD3!s8-oQ7>QG!s8/lQAkQGn!s8-iQANQGk!s8-fQA1QGh!s8-cQ@cQGe!s8-`Q@FQGb!s8-]Q?xQG_!s8-ZQ?\QG\!s8-WQ??QGY!s8-TQ>qQGV!s8-QQ>TQGS!s8-NQ>7QGP!s8+!s>&=DQGMg03OZ!s7%O!3Te$oQ!07^2!#`$&G5!#`Q$O2O2g03PdSH0Q:s!#`F;>!#53&H!#`{$:!1|h$!087,!sC$!s'$3Q4rQH2QDAO!#Sg'f0Q3t!#Y4%!si$6Q=hp+02\f2!+h6%!s^+=cO2SH4!#8-$!s<,!08a$H5Q=kQH3QH4!sB-m!+gj$H3!+gjBH2QH2!'c|%!t|%6!07o$Q!05&,H5!+fr;=|Q!0-t,8O2SH7p,!0-t&H!+my-!+cp?2!+cp&!+cv%Q=S!#RP+DBQDC!wo'MO2!vV&GLO2O6O8!xI&!/y/2!xI+6!xI,Q!xDD!#9~$H9!xD1>7!v<&:!x:'[!x::9!x:$>I!x:2!s^'>FO2SH!3zk%!s<,!/z2$H<!x:$:QH;!sB-!/z#%H:!x:IH6!/z#%!/x|,H<!x/<>NQ>QQ!wo^>A!wo-\QD]!w='PO2SH=!wr'OO2SH>O6SH?!wx,!/hX1!wx+7!wxN!#>M%H@!wx2T!wx&A!wx'm!wx:@!wx%f!wx2!s^'>!}4$!+k,%!s<,!#>m$HC!wx$AQHB!sB-!/iP%HA!wxMcQ>iQ!/hM,HC!wx=kQ>n!wx`^!wx-nQDo!w='SO2SHD!wx'RO2SHEO6SHF!wx+!/X%2!wx+8!wxO!#Bt$HG!wx2q!wx&H!vf&E0!wx:G!wx$?4!wx2!s^'?1O2SHI!wx&!s<+!/Y+$HJ!wx$HQHI!sB-!/Xy%HH!wxL!/Xy$!/Wv,HJ!wx<?9Q?<!wx`{!wx,E1QE2!w='VO2SHK!wx'UO2SHLO6SHM!wx,!/GR1!wx+9!wxO!{T&N!wx1??!wx&O!wx'B!wx:N!wx%Q!wx2!s^'?NO2SHP!wx&!s<+!/HU$HQ!wx$OQHP!sB-!/HJ%HO!wxMNQ?TQ!/GG,HQ!wx=VQ?Y!wx_?I!wx-CQED!w='YO2SHR!wx'XO2SHSO6SHT!wx,!/7-1!wx+:!wxO!#Kj$HU!wx2\!wx&V!wx'T!wx:U!wx%m!wx2!s^'?jO2SH!+;K%!s<,!/81$HX!wx$VQHW!sB-!/7~%HV!wxMjQ?pQ!/6{,HX!wx=rQ?u!wx`!#ug,EUQEV!w='\O2SHY!wx'[O2SHZO6SH[!wx+!-~W2!wx+;!wxO!#P9$H\!wx2x!wx&]!wx'f!wx:\!wx$@;!wx2!s^'@8O2SH!4wn%!s<,!/#Z$H_!wx$]QH^!sB-!/#O%H]!wxL!/#O$!-~L,H_!wx<@@Q@C!wx_@3!wx-gQEh!w='_O2SH`!wx'^O2SHaO6SHb!wx,!-n$1!wx+<!#DZN!#T`$Hc!wx1@F!wx&d!wx'x!wx:c!wx%X!wx2!s^'@UO2SH!32<%!s<,!#@~%f!wx$dQHe!sB-!-nx%Hd!wxMUQ@[Q!-mu,Hf!wx=]Q@`!wx`P!wx-yQEz!w='bO2SHg!wx'aO2SHhO6SHi!wx,!-]Q1!wx+=!wxO!#Y/$Hj!wx2c!wx&k!vf&F;!wx:j!wx%u!wx2!s^'@rO2SH!5Mw%!s<,!-^T$Hm!wx$kQHl!sB-!-^I%Hk!wxMrQ@xQ!-]F,Hm!wx=zQ@}!wx`m!wx,F<QF=!w='eO2SHn!wx'dO2SHoO6SHp!wx+!-Lz2!wx+>!wxO!#]V$Hq!wx1A1!wx&r!wx'M!wx:q!wx$AC!wx2!s^'A@O2SH!30m%!s<,!,hc$Ht!wx$rQHs!sB-!,hX%Hr!wxL!-Mr$!-Lo,Ht!wx<AHQAK!wx_A;!wx-NQFO!w='hO2SHu!wx'gO2SHvO6SHw!wx,!-<K1!wx+?!wxN!#a}%Hx!wx2N!wx&y!wx'_!wx:x!wx%`!wx2!s^'A]O2SHz!wx&!s<+!,P:$H{!wx$yQHz!sB-!,Wx%Hy!wxM]QAcQ!-<@,H{!wx=eQAh!wx`X!wx-`QFa!w='kO2SH!$5z&GjO2SH}O6SH~!wx,!-'t1!wx+@!wxO!#fL$I0!wx2k!wx%I1!wx'q!wx9!s_$6QA}!wx1!s^+AzO2SI2!wx%!s<,!~8%I3Q=kQI1QI2!sB,!-+l&I1!wxMzQB1Q!-'i,I3!wx<B3QB6!wx`u!wx-rQF!v|'GnO2SI!%`f&GmO2SI5O6SI!#]<+!,vN2!wx+A!wxO!sM$SI7!wx17>!wx&8!vf&G!#NN9!s_$6QB!#5l1!s^+B@O2SI!2S-%!s<,!#5l$I:!wx$8QI9!sB-!#5l%I8!wxL!,wF$!,vC,I:!wx=HQB!#5l_<n!wx,GCQGDQG!wm+!uK$;O6SI<!wm,!,es0!wm+D3O2SI=!wp2I=!wK,3!|E'>!v9&!sh'!$AN%I?!wZ1]!tU$!+Rf%I@O6QB_p+027!w],!sp'B\O2SI!6'~%!s<,!,ff$IB!w]$>QIA!sB-!#5Q%I>!w]M\QBcQ!,dg,IB!w]=hQBkf0QH7p!,_o&IC!wj\!$%$$=4Q!18M02WO3SI!3fR/SIE!x=']!w@$pQI?!$EE,!sq&BVQBW!16>-!sq%F!sq/Q1pQB!/YO$eQI=QI@O6SIG!xw,!,U+0!xw,4O2SIH!xw3H!xw-n!xw&I!xw-n!xw-J!xw93_O2SIKO6QB}!xw2!sp'BzO2SIL!xw&!s<+!#6P%M!xw$IQIL!sB,!,Ul&II!xwMzQC1Q!,Ti,IM!xw<C3QC5Q!xjdBtQBuQ!xZ3N!xZ4J!xZ6wQBxQ!xJ6!$l=%QIHQIKO6SIOO8O5Q2qQG|QGvQ2x!#vu$O2g03Q@SIPQGq!$A8%BpQD4QIPQGp!s8'NQD3!s8$o!s8':QG!s8%l!$bY&nQGn!s8$i!s8'QQGk!s8$f!s8'4QGh!s8$c!%gz&fQGe!s8$`!s8'IQGb!s8$]!&I~&{QG_!s8$Z!s8'_QG\!s8$W!s8'BQGY!s8$T!s8&>tQGV!s8$Q!s8'WQGS!s8$N!s8':QGPQI!,UP'!s;$=HQGMp+02k!3&80!s$3SIQ!,T&$!vt$tQGyQ2!3$O+f!+]A$SIR!3$L,SIS!|5$!sJ-eO2SITQ1GQ3PO1SIUO3SIV!sL3jO2SIWQBNO3SIX!sD3kO2SIYQ!5$o+CDO2O1SIZO3SI[!sU3ZO2SI\Q1G!36k,SI]O3SI^!sR24<O2SI_!3&;$I`!sp3[O2SIa!sp$YO1SIbO3SIc!sL3WO2SId!tm$|O1SIeO3SIf!sL3!~^$gQ1G!,J'$3SIh!sI3`O2SIi!vJ$[O1SIjO3SIk!sL3bO2SIl!v+%Q3d!#9Y%mO1SInO3SIo!sW3dO2SIp!sW&1JQ3P!4pZ%!s`%qO!5BM$SIrO1SIsO3SIt!sj3XO2SIu!sj6!2|l+!sm+vO1SIwO3SIx!sm3gO2SIy!u{$!,QC&SIzO3SI{!sN0]O2SI|Q1GQCCO1SI}O3SI~O2SJ0O2SJ1O2SJ2O2SJ3O2SJ4O2SJ5O2SJ6O2SJ7O2SJ8O2SJ9O2SJ:O2SJ;!~g$RLSJ<Q1=Q!zt$!+h-'3<!+h--J=g03RjSJ>QCK!$FI&1!{L+fYQ2Y!1:N$1=!{b,2SJ?O6QISQ!4Up+1SO!4Uo1!|7'pB012LQJ?!ul'!sT+!sI+eQ1@f!+Xj$f0O6i2c1ApB212cQ2qQIVQJ;Q!uC&T!uC&J=Q!u'&!$H+$1QIUfYQ2e!t}+IUO2SJ@O6QIV!tw&IU!tq/IU!tk,@!tk&IU!s=$!t_'e!t_%!tZ-XQJ:!tZ'W!tZ4!$Ht$1QBNfYQ2j!tZ+BNO2SJAO6QIX!tZ&BN!tZ/BN!tZ,A!tZ&BN!s=$!tZ'j!tZ4[QJ9!tZ'Y!tZ4k!v6'ZfYQ2k!v6,ZO2SJBO6QI[!v6'Z!v60Z!tZ,B!v6'Z!s=$!tZ'k!tZ4^QJ8!tZ'\!tZ4Z!tZ']fYQ2Z!tZ,]O2SJCO6QI^!tZ']!tZ0]!tZ,C!tZ']!s=$!tZ'Z!tZ4`QJ7!zY'!$7V%!5Ur$!z]-M!s~'p+03:QI_fUQ4<Q4G!,;:$Q4<Q2m!#AP$O6!s|$cQJ6!uX'a!uX4[!uX'bfYQ2[!uX,bO2SJDO6QIc!uX'b!uX0b!uX,D!uX'b!s=$!uX'[!uX4fQJ5!tZ'd!tZ4W!tZ'efYQ2W!tZ,eO2SJEO6QIf!tZ'e!tZ0e!tZ,E!tZ'e!s=$!tZ'W!tZ4hQJ4!tZ'g!tZ4_!#3Y'Q2N!#3X$_!#3X,!3@v%SJFO6QIh!#3W'!,aK$!#3V/!#9B%!tn'F!#3U'!sR&!sG'!tx'_!tx4kQJ3!tx'i!tx4`!vT'jfYQ2`!vT,jO2SJGO6QIk!vT'j!vT0j!td,G!vT'j!s=$!tZ'`!tZ4oQJ2!tZ'l!tZ4b!vT,3dO1SJHfYQ2b!tb+JH!zU$!t:&lQJH!+pq'JH!tj0n!tj+!4ed0Q3dQImQ!4eNf=;Q65!$ba%=;Q5A!3Se'!$N0J!,sS$cO2SJIQ1JQJI!1cZ$!$NB>8!ut&JH!u[$!w0'b!w04tQJ1!w0'p!w04d!w0-XO1SJJfYQ2d!w0,J!w0/pQJJ!w0,J!w00s!w0<XQIr!w00!$lcA!$fhElQ5YO3!w>,!s=+!4+n$8V!wM%3!sM$!wTH!s+$!49k2Q8C!5CU$!#A@$8CQ!#Ay'!wc'!$fl$Q!49i0!wd,J!v7$!wd'd!wd4xQJ0!wd'u!wd4X!wd,!#Bj-!3V=11NO2SJK!#Bu+JLO1SJMfYQ2X!x8,M!x8/uQJM!x8,M!x80w!x8;JLQIv!x83!$m3A!x;E!x&27S!3]F0!6w}&!,XV%!xfC7S!xfW!s+$!$lm,!xo+!xd%49f2Q!w$-!s@/Q36f2!s@+!y,1!$ls&!3\+,!4@8-3!yJ9M!wI$!yJ'X!yJ4{QI~!yJ'y!yJ4g!#7n&zfYQ2g!#7n+zO2SJNO6QI{!#7n&z!xf0z!#7n+N!y>'z!s=$!tZ'g!tZ0!tQ&|!tQ4]!tQ'}fYQ2]!tQ,}O2SJOO6QI~!tQ'}!tQ0}!tQ,O!tQ'}!s=$!tQ']!tQ/!-#,>QGteQ2qQGuQGxQ2q!5Gy$QGrQ!1bb$GLO5Q!5Hh&QGrQ!1Cg$GOO5SJP!s@1T!s@$RO5SJQ!s@1q!s@$UO5SJR!s@0!0\:$GXO5SJS!s@1\!s@$[O5SJT!s@1x!s@$^O5SJU!s@0!/tp$GaO5SJV!s@1c!s@$dO5SJW!s@0!/JR$GgO5SJX!s@1N!s@$jO5SJY!s@1k!s@$mO5SJZ!s=,!-d<$G2O5SJ[O2SJ\O2SJ]O2SJ^O2SJ_O2SJ`O2SJaO2SJbO2SJcO2SJdO2SJeO2g03SoSJf!sv$q!wH+!$Q\%!s>&p!s>-kQD3!s>'o!s>,!$Qh$!s>&l!s>,!$Qn$!s>&i!s>-NQGk!s>'f!s>-1QGh!s>'c!s>,!$R$$!s>&`!s>-FQGb!s>']!s>,!$R4$!s>&Z!s>-\QG\!s>'W!s>-?QGY!s>'T!s>,!$RF$!s>&Q!s>-TQGS!s>'N!s>-7QGPg03U>SJg!,EX+!1^7$!sI%!#@fdLQ65!+hKO!s]%}Q=}!#@I-!$xC4=SQDCO9!s-%Q>AQH?Q!$z|-!$|h$=c!+b:$JhQ!+Xt$=DO2!#ak1!uUA!%#^V!+iQ$!+S`,!sS?!+RM$!vA+!vCG!uR&~Q>OO2Q!+R]$=}!uO%!vP=21Q!u}%>F!u}&eQH=QH>O6O=!vf'^QHF!vf:TO2SJ!+DH&!vf~!vf4Z!vfI_!vf^l!vf&m!vfJ!+Bb&!vf+DQHE!vf/{QHM!vf:qO2SJjQ!+/,$!vf~!vf4w!vfI|!vf]?:!vf%?;!vfJ!u}$?1!vf,KQHL!vf-?IQHT!vf9??O2SJk!vf$B!vf~!vf4!'kd,!sS?!'jQ$!vfZW!vf&X!vfJ!u}$?N!vf,RQHS!vf/eQH[!vf:\O2SJl!vf$T!vf~!vf5a!vfIf!vf^s!vf&t!vfJ!u}$?j!vf,YQHZ!vf-@3QHb!vf:xO2SJm!vf$f!vf~!vf5~!vfH!';a$!vfY@A!vf%@B!vfJ!u}$@8!vf,`QHa!vf/PQHi!vf9@FO2SJn!vf$x!vf~!vf4@!,-bH!&z~$!vfZ^!vf&_!vfJ!u}$@U!vf,gQHh!vf/mQHp!vf:cO2SJoQ!&gx$!vf~!vf4i!vfIn!vf^{!vf&|!vfJ!$Hp$r!vf,nQHo!vf-A;QHw!vf9A1O2SJp!vf$M!vf~!vf4A!+DiH!&G2$!vfYA!,;R%AJ!vfJ!u}$A@!vf,uQHv!vf/XQH~!vf:NO2SJq!vf$_!vf~!vf5!&P]H!&'y$!vfZf!vf&g!vfJ!u}$A]!vf,|QH}!vf/uQI6!vf:kO2SJr!vf$q!vf~!vf5!+j7H!%gv$!vfYB4!vf%B5!vfJ!u}$Az!vf+I4QI5!vf-<nQI<!vf97>O2SJsQ!%Q4$!vf~!vf3<!'\gHB!~6^B!~6&B!~6K!u}$B!~6,G4QI;!vf-IEQIGQ!$6@-!vf+3!zN$tQ!$<,$!vf93!#ks@!%Tk8!%YMW!#fJ$fQ5V!%T3%!5`5&QBfO7SJu!%Ug_!,?Z%!t3'=1O3SJv!x=H!s[%Jv!-n2$Jw!xK2!%ZeO!wB%5aQ66!xV$!5$f$O2SJx!w^'VQ1Jf2!-{u$J!%vr+Jy!-lu$JzQ=O!y/&!%[%51!4M~$p+02iO3SJ{!yG4!x^$B\!}/,!$A'$!yG,NQIO!yG:nO2SJ|!yG$J!yGo!xKqBPO3SJ}!xKO}!xK&~!xK_!x25mO2SK0!x2+K0!x2%K1!x2<Q!wx6!w7$B!#6%,!$@Y$O=Q2qQJPQJ!#c:'q!#i='!#e22!s>,!#e20!s>+!#e21!s>+!#e21!s>,!#e20!s>,!#e20!s>+!#e21!s>,!#e20!s>+!#e21!s>,!#e20!s>,!#e20!s>+!#e21!s>,!#e2$g!#e2%!2%n$!sA%!#djc>=Q65!,6^O!s]%OQ>O!#dj@>AQD]O9!s-%!#a&;>F!#a&$K!z7$DmQ>7!#;j~!#;j%!#d=$!#a&O!vA+!#;jL>P!#a&->O!#;jE!u}%>!#gw$!#a&0!vf&!#a&9>F!#a&$K3Q!#a&$!vf~!vf4!#a&N!vfY!#a&,!vfI!u}$?1!vf,!#a&'!vf%!#a&:>F!#a&$K4!vf$B!vf~!vf4!#a&O!vfZ!#a&+!vfI!u}$?N!vf,!#a&'!vf&!#a&9>F!#a&$K5!vf$T!vf~!vf5!#a&N!vfZ!#a&+!vfI!u}$?j!vf,!#a&'!vf%!#a&:>F!#a&$K6!vf$f!vf~!vf5!#a&N!vfY!#a&,!vfI!++Z&!vf+!#a&'!vf&!#a&9>F!#a&$K7!vf$x!vf~!vf4!#a&O!vfZ!#a&+!vfI!'DV$U!vf,!#a&'!vf&!#a&9>F!#a&$K8Q!#a&$!vf~!vf4!#a&N!vfZ!#a&+!vfI!u}$@r!vf,!#a&'!vf%!#a&:>F!#a&$K9!vf$M!vf~!vf4!#a&O!vfY!#a&,!vfI!u}$A@!vf,!#a&'!vf&!#a&9>F!#a&$K:!vf$_!vf~!vf5!#a&N!vfZ!#a&+!vfI!u}$A]!vf,!#a&'!vf&!#a&9>F!#a&$K;!vf$q!vf~!vf5!#a&N!vfY!#a&,!vfI!u}$Az!vf+!#a&+!vf%!#a&:>F!#a&$K<Q!#a&$!vf~!vf3!#a&O!vfZ!#a&+!vfI!u}$B!~6,!#a&+!vf%!#a&:>F!#a&$K=Q!#a&$!vf93!#Za~!#Za9!w3%!#_xI!#_j$!w3-!#ZEX>CQ!#_G&JzQ>!$}/%!#Z0E!v^%B\!{/,!#_&'!wG&!#_&9>F!#_&$K>!wG$J!wG~!wGZ!#^tH!#^f$!wGg!#^\&K1!wGP!&D:$!#3P,!#^Q/QQJd!#^Q,!$HN%!#^Q3!s>+!#^Q1!s>'!#^Q2!s>'!#^Q2!s>+!#^Q1!s>+!#^Q1!s>'!#^Q2!s>+!#^Q1!s>'!#^Q2!s>+!#^Q1!s>+!#^Q1!s>'!#^Q%g!#^Q&!sA-!#^9dZQ65!,U]O!s]%lQ>l!#^9A^QDoO9!s-%!#ZQ<!$<U%K?Q!#ZQ%T!#8y~!#8y&!#]d$!#ZQOZ!#8yTm!#ZQ/l!#8yF!u}$?1!u}&!#ZQ/!vf$!#ZQ;!$<U%K@Q!#ZQ%!vf~!vf2!#ZQP!vfY!#ZQ,!vfH!u}$?N!vf,!#ZQ+!vf%!#ZQ:!$<U%KAQ!#ZQ%!vf~!vf3!#ZQO!vfY!#ZQ,!vfH!u}$?j!vf,!#ZQ+!vf$!#ZQ;!$<U%KBQ!#ZQ%!vf~!vf3!#ZQO!vfX!#ZQ-!vfH!u}$@8!vf,!#ZQ+!vf%!#ZQ:!$<U%KCQ!#ZQ%!vf~!vf2!#ZQP!vfY!#ZQ,!vfH!u}$@U!vf,!#ZQ+!vf%!#ZQ:!$<U%KDQ!#ZQ%!vf~!vf3!#ZQO!vfY!#ZQ,!vfH!u}$@r!vf,!#ZQ+!vf$!#ZQ;!$<U%KEQ!#ZQ%!vf~!vf2!#ZQP!vfX!#ZQ-!vfH!u}$A@!vf,!#ZQ+!vf%!#ZQ:!$<U%KFQ!#ZQ%!vf~!vf3!#ZQO!vfY!#ZQ,!vfH!u}$A]!vf,!#ZQ+!vf%!#ZQ:!$<U%K!'oK$q!vf~!vf5!#ZQO!vfX!#ZQ-!vfH!'n/$z!vf+!#ZQ,!vf$!#ZQ;!$<U%KHQ!#ZQ%!vf~!vf2!#ZQP!vfY!#ZQ,!vfH!u}$B!~6,!#ZQ,!vf$!#ZQ;!$<U%KIQ!#ZQ%!vf83!#V0~!#V0:!w3$!#ZQP!w3,!#V0Y`!#ZQ/!0@=$!#V0G!v^$B\!{/,!#ZQ+!wG%!#ZQ:!$:U%KJQ!#ZQ%!wG~!wGX!#ZQO!wGf!#ZQ-!wGN!v^$B!#3P,!#ZQ/RQJc!#ZQ,!${_%!#ZQ3!s>+!#ZQ1!s>'!#ZQ2!s>'!#ZQ2!s>+!#ZQ1!s>+!#ZQ1!s>'!#ZQ2!s>+!#ZQ1!s>'!#ZQ2!s>+!#ZQ1!s>+!#ZQ$g!#ZQ&!v%-!#Z9dwQ65!,omO!s]$?:Q?:!#Z9A{QE2O9!s-%!#VQ;?1!#VQ%KQ!#VQ%q!#8a~!#8a&|Q!#VQSw!#8aS?;!#VQ-?:!#8aF!u}$?N!u}&!#VQ/!vf%!#VQ9?1!#VQ%LQ!#VQ%!vf~!vf3!#VQO!vfY!#VQ+!vfI!,j0$j!vf,!#VQ+!vf$!#VQ:?1!#VQ%MQ!#VQ%!vf~!vf3!#VQO!vfX!#VQ,!vfI!u}$@8!vf,!#VQ+!vf%!#VQ9?1!#VQ%!,S>$x!vf~!vf4!#VQP!vfY!#VQ+!vfI!u}$@U!vf,!#VQ+!vf%!#VQ9?1!#VQ%OQ!#VQ%!vf~!vf3!#VQO!vfY!#VQ+!vfI!21i$r!vf,!#VQ+!vf$!#VQ:?1!#VQ%PQ!#VQ%!vf~!vf2!#VQP!vfX!#VQ,!vfI!u}$A@!vf,!#VQ+!vf%!#VQ9?1!#VQ%QQ!#VQ%!vf~!vf3!#VQO!vfY!#VQ+!vfI!u}$A]!vf,!#VQ+!vf%!#VQ9?1!#VQ%RQ!#VQ%!vf~!vf3!#VQO!vfX!#VQ,!vfI!u}$Az!vf+!#VQ,!vf$!#VQ:?1!#VQ%SQ!#VQ%!vf~!vf2!#VQP!vfY!#VQ+!vfI!u}$B!~6,!#VQ,!vf$!#VQ:?1!#VQ%TQ!#VQ%!vf83!#R0~!#R0:!w3$!#VQP!w3,!#R0Y}!#VQ/y!wA&!#R0E!v^$B\!{/,!#VQ+!wG%!#VQ9?1!#VQ%UQ!#VQ%!wG~!wGX!#VQO!wGf!#VQ-!wGN!v^$B!#3P,!#VQ/SQJ!#TA'q!%Rp'!#VQ2!s>,!#VQ0!s>+!#VQ1!s>+!#VQ1!s>,!#VQ0!s>,!#VQ0!s>+!#VQ1!s>,!#VQ0!s>+!#VQ1!s>,!#VQ$!#V9$WQ!3'+$!sA%!#V9c?EQ65!-,3O!s]%WQ?W!#V9@?IQEDO9!s-%!#RQ<N!#RQ%VQ!#RQ$??!#8I~!#8I%!#Ud$!#RQO!vA+!#8IMX!#RQ/W!#8IF!,le$j!u}&!#RQ-!vf%!#RQ;N!#RQ%W!vf$f!vf~!vf5!#RQN!vfY!#RQ-!vfH!u}$@8!vf,!#RQ'!vf&!#RQ:N!#RQ%X!vf$x!vf~!vf4!#RQO!vfZ!#RQ,!vfH!u}$@U!vf,!#RQ'!vf&!#RQ:N!#RQ%!+H@$;!vf~!vf5!#RQN!vfZ!#RQ,!vfH!u}$@r!vf,!#RQ'!vf%!#RQ;N!#RQ%Z!vf$M!vf~!vf4!#RQO!vfY!#RQ-!vfH!u}$A@!vf,!#RQ'!vf&!#RQ:N!#RQ%!+Ju&!vf~!vf4!#RQN!vfZ!#RQ,!vfH!+I7&!vf+!#RQ'!vf&!#RQ:N!#RQ%\!vf$q!vf~!vf5!#RQN!vfY!#RQ-!vfH!u}$Az!vf+!#RQ+!vf%!#RQ;!5$9%K]Q!#RQ$!vf~!vf3!#RQO!vfZ!#RQ,!vfH!u}$B!~6,!#RQ+!vf%!#RQ;!4iN%K^Q!#RQ$!vf93!#N0~!#N09!w3%!#RQO!w3-!#N0X?K!#RQ-?G!wA&!#N0E!v^$B\!{/,!#RQ'!wG&!#RQ:!17s$SK_!wG$J!wG~!wGZ!#RQN!wGg!#RQ,!wGO!v^$B!#3P,!#RQ/TQJa!#RQ,!%~%%!#RQ3!s>+!#RQ1!s>'!#RQ2!s>'!#RQ2!s>+!#RQ1!s>+!#RQ1!s>'!#RQ2!s>+!#RQ1!s>'!#RQ%g!#RQ&\!sA,!#R9daQ65!-=_O!s]%sQ?s!#R9AeQEVO9!s-%!#NQ<j!#NQ%!--{%Q?\!#81~!#81&!#Qd$!#NQOa!#81Tt!#NQ/s!#81F!-,_%!u}&!#NQ/!vf%!#NQ:j!#NQ%aQ!#NQ%!vf~!vf2!#NQP!vfY!#NQ,!vfH!u}$@U!vf,!#NQ+!vf%!#NQ:j!#NQ%bQ!#NQ%!vf~!vf3!#NQO!vfY!#NQ,!vfH!-/r$r!vf,!#NQ+!vf$!#NQ;j!#NQ%cQ!#NQ%!vf~!vf2!#NQP!vfX!#NQ-!vfH!u}$A@!vf,!#NQ+!vf%!#NQ:j!#NQ%dQ!#NQ%!vf~!vf3!#NQO!vfY!#NQ,!vfH!u}$A]!vf,!#NQ+!vf%!#NQ:j!#NQ%eQ!#NQ%!vf~!vf3!#NQO!vfX!#NQ-!vfH!u}$Az!vf+!#NQ,!vf$!#NQ;j!#NQ%fQ!#NQ%!vf~!vf2!#NQP!vfY!#NQ,!vfH!u}$B!~6,!#NQ,!vf$!#NQ;j!#NQ%gQ!#NQ%!vf8!#J0~!#J0;!w3$!#NQP!w3,!#J0Yg!#NQ/!1rf3!#J0<!v^$B\!{/,!#NQ+!wG%!#NQ:j!#NQ%hQ!#NQ%!wG~!wGX!#NQO!wGf!#NQ-!wGN!v^$B!#3P,!#NQ/UQJ`!#NQ,!&M:%!#NQ3!s>+!#NQ1!s>'!#NQ2!s>'!#NQ2!s>+!#NQ1!s>+!#NQ1!s>'!#NQ2!s>+!#NQ$g!#NQ&x!sA,!#N9d~Q65!-IAO!#D,$AQ@A!#N9@@3QEhO9!s-%!#JQ;@8!#JQ%iQ!#JQ%x!#7q~!#7q%!#Md$!#JQP~!#7qS@B!#JQ-@A!#7qF!u}$@U!u}&!#JQ-!vf&!#JQ9@8!#JQ%jQ!#JQ%!vf~!vf3!#JQO!vfY!#JQ+!vfI!u}$@r!vf,!#JQ'!vf%!#JQ:@8!#JQ%!+w;$M!vf~!vf4!#JQP!vfX!#JQ,!vfI!+uw$@!vf,!#JQ'!vf&!#JQ9@8!#JQ%lQ!#JQ%!vf~!vf3!#JQO!vfY!#JQ+!vfI!2]o$]!vf,!#JQ'!vf&!#JQ9@8!#JQ%!+yp&!vf~!vf4!#JQO!vfX!#JQ,!vfI!+x2&!vf'!#JQ+!vf%!#JQ:@8!#JQ%nQ!#JQ%!vf~!vf2!#JQP!vfY!#JQ+!vfI!u}$B!~6,!#JQ+!vf%!#JQ:@8!#JQ%oQ!#JQ%!vf8!#F0~!#F0:!w3%!#JQP~!#F0a@5!#JQ-@1O!#F0K!v^$B\!{/,!#JQ'!wG&!#JQ9@8!#JQ%pQ!#JQ%!wG~!wGX!#JQO!wGf!#JQ,!wGO!v^$B!#3P,!#JQ/VQJ!$C#'q!&pK'!#JQ2!s>,!#JQ0!s>+!#JQ1!s>+!#JQ1!s>,!#JQ0!s>,!#JQ0!s>+!#JQ%!#J9$`Q!3`M$!sA%!#J9c@LQ65!-P1O!s]%^Q@^!#J9APQEzO9!s-%!#FQ<U!#FQ%!&JT$;Q@F!#7Y~!#7Y&Q!#FQS@!&C+T@_!#FQ/^!#7YF!u}$@r!u}&!#FQ/!vf$!#FQ;U!#FQ%!&JT$M!vf~!vf4!#FQO!vfY!#FQ-!vfH!&JT$@!vf,!#FQ+!vf%!#FQ:U!#FQ%s!vf$_!vf~!vf5!#FQN!vfZ!#FQ,!vfH!u}$A]!vf,!#FQ+!vf%!#FQ:U!#FQ%t!vf$q!vf~!vf5!#FQN!vfY!#FQ-!vfH!2}%$z!vf+!#FQ,!vf$!#FQ;U!#FQ%uQ!#FQ$!vf~!vf3!#FQO!vfZ!#FQ,!vfH!u}$B!~6,!#FQ,!vf$!#FQ;U!#FQ%vQ!#FQ$!vf9!#B0~!#B0;Q!#FQS@!&K?b@R!#FQ/!4cZ$!#B0G!v^$B\!{/,!#FQ+!wG%!#FQ:U!#FQ%w!wG$J!wG~!wGZ!#FQN!wGg!#FQ-!wGN!v^$B!#3P,!#FQ/WQJ^!#FQ,!'7\%!#FQ3!s>+!#FQ1!s>'!#FQ2!s>'!#FQ2!s>+!#FQ1!s>+!#FQ$g!#FQ&c!sA,!#F9diQ65!-R/O!s]%{Q@{!#F9AmQF=O9!s-%!#BQ<r!#BQ%xQ!#BQ%c!#7A~!#7A&n!#BQTi!#7AT|!#BQ/{!#7AF!,]l$@!u}&!#BQ/!vf%!#BQ:r!#BQ%yQ!#BQ%!vf~!vf3!#BQO!vfY!#BQ,!vfH!u}$A]!vf,!#BQ+!vf%!#BQ:r!#BQ%zQ!#BQ%!vf~!vf3!#BQO!vfX!#BQ-!vfH!u}$Az!vf+!#BQ,!vf$!#BQ;r!#BQ%{Q!#BQ%!vf~!vf2!#BQP!vfY!#BQ,!vfH!u}$B!~6,!#BQ,!vf$!#BQ;r!#BQ%!&g-$?!vf:!#>0~!#>0;n!#BQTi!#>0bo!#BQ/k!#>0L!&fU$\!{/,!#BQ+!wG%!#BQ:r!#BQ%}Q!#BQ%!wG~!wGX!#BQO!wGf!#BQ-!wGN!,Kv$!#3P,!#BQ/XQJ]!#BQ+!'Rm&!#BQ2!s>,!#BQ0!s>+!#BQ1!s>+!#BQ1!s>,!#BQ$!#B9$fQ!3oy$!sA%!#B9cA7Q65!-O;O!s]%IQAI!#B9@A;QFOO9!s-%!#>Q;A@!#>Q%~Q!#>Q$A1!#7%~!#7%%!#Ad$!#>QO!vA+!#7%LAJ!#>Q-AI!#7%F!u}$A]!u}&!#>Q-!vf&!#>Q9A@!#>Q$L0!vf$q!vf~!vf5!#>QN!vfY!#>Q,!vfH!u}%Az!vf+!#>Q+!vf%!#>Q:A@!#>Q$L!s4$GB!vf~!vf4!#>QO!vfZ!#>Q+!vfI!s_$B@!vf+!#>Q+!vf%!#>Q:A@!#>Q$L!t=$I?!vf:!#:0~!#:0:!w3%!#>QO!w3-!#:0XA=!#>Q-A9!#:0K!v^%B\!{/,!#>Q'!wG&!#>Q9A@!#>Q$L3!wG$J!wG~!wGZ!#>QN!wGg!#>Q,!wGO!v^$B!#3P,!#>Q/YQJ\!#>Q,!'i~%!#>Q3!s>+!#>Q1!s>'!#>Q2!s>'!#>Q%g!#>Q&N!sA,!#>9dTQ65!-GUO!s]%fQAf!#>9AXQFaO9!s-%!#:Q<]!#:Q%4Q!#:Q%N!#6i~!#6i&Y!#:QTT!#6iTg!#:Q/f!#6iF!u}$Az!u}&!#:Q/!vf$!#:Q;]!#:Q%5Q!#:Q%!vf~!vf2!#:QP!vfY!#:Q,!vfH!u}$B@!vf+!#:Q,!vf$!#:Q;]!#:Q%6Q!#:Q%N!#60~!#60OY!#:QTT!#60bZ!#:Q/V!#60L!v^$B\!{/,!#:Q+!wG%!#:Q:]!#:Q%7Q!#:Q%!wG~!wGX!#:QO!wGf!#:Q-!wGN!v^$B!#3P,!#:Q/ZQJ[!#:Q,!'}7%!#:Q3!s>+!#:Q1!s>'!#:Q%g!#:Q&k!sA,!#:9dqQ65!-:}O!#3m$4QB4!#:9AuQFsO9!s-%!#6Q<z!#6Q%8!#6Q&k!#6Q~!#6Q&v!#6QTq!#6QSB5!#6Q-B4!#6QF8!#6Q&k!#6Q3!vf$!#6Q;z!#6Q%9!#6Q&k!~0~!~0Qv!#6QTq!~0cw!#6Q/s!~0M9!#6Q&k!#6Q3!wG%!#6Q:z!#6Q%:!#6Q&!wG~!wGX!#6QO!wGf!#6Q-!wGN:!#6Q&k!#6Q2!#6H'!+4B&!#6H2!s>,!#6H$!#60$oQ!3l7$!sA%!#60c<jQ65!-%DO!#3L$IQB!#`VA<nQGDO9!s-%!~H<B!#UF&;!~H&7>!z#~!z#PB!#UFT!vf+!z#[B!#UF/<l!z#M;!~H&!v^%!~H/!wG&!~H:B!#UF&<!~H&!wG~!wGY!~HO!wGg!~H-!wGO!'&$$z!wG,!~H'!+C^<!6P|$GvQGwQIQ!,l7$fWf1g03VUf1Q2mQ2mQ5Lf0O5O2i2d2Hr!u,$d!s+$0!sv1i2e4HBT!3T1$ei2f3H!3Uk%!:PS$e!s+-f!s>~!s>Xi2g3Hm!4:c$g!s+$bi2h4__rc!s4$h!uh$gi2i4Hinv!s4$i!20t$n211100001012!s/$0!+y>$bi2j3Hf!vQ%j!sSEk2H!7Dk$k!sRC!s+$2!sL'0!sL-123000i2l1!uO%li2m4Hsok!s4$mi2n3Hfb!s3$ni2o3Hv!s3%oi2p5Hpin!uy%pi2q4Hsc!x;%q!s+$<i2r3P2'!s3$ri2s4ROD!{9%si2t4RODS!s4$ti2u4Hst!:Sv$ui2v4Hsda!s4$vi2w3Hdo!s3$wi2x3Ht!tx%xi2y2H!s2%yi2z4Htt!t:%zi2{4Hsp!s4%{i2|3Cml!uz$|i2}6Celem!9l3$}!v2+0!w+;~5Cbas!7oG$~!va7!sU0303CexpB0130!sSE13Cst!sS$1!sS=i321!v'$3!+~=$!6sR$!xB%!:su%!t8?!s^%0127i335Csta!t@%3!uqD344Cop!sT%4!uCE53Chm!sS$5!sSE63Ch!wY$36!sSE73CBC!sS$7!sSE83CDP!sS$8!|QD393CH!sS%9!|RH8!tNC!s+$9!x;?:1C!w[$:i3;3_H1!tL$;i3<2M!tX%<!uZE=2MS!sR$=!sRE>3_H!s3$3>!sSE?2_H!sR$?!u_H:!sLH;!sLH<!wG?!{''3?i3@2HD!s2$@!uFEA4HPB'!sT$A!sTEB3HS!sS%B!x0?C3HL'!tb$Ci3D2MF!sY$Di3E3HAG!s3$E!sf+!|k<F3HR!{;%F!sSC!s+$!xY+1!sL4i3G2H!yl%Gi3H3Hf!y`%Hi3I3Hf!yA%I!taEJ3Hmf!sS$J!vKEK3HF!sS%K!xNG!yhA2!sy$L3HB!x[%Li3M2P!|&%Mi3N2P!xm%!7Y5$>i3O3P1!{<%Oi3P4regs!s4$Po").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Loop1.
(* [comment removed for export] *)
Variables (FC BC : arr) (HM OL SL MC : Z).
Local Abbreviation V DL HP HL DP := (U FC DL HP HL HM DP BC OL SL MC).

(* [comment removed for export] *)
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.

Lemma l1_step : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0xa0)) : word) m s6p_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrP.f_build_tree + 0xd8)) : word) else ((waddr! (AddrP.f_build_tree + 0xa0)) : word)) m' s6p_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hsp RFC.
  intros regs m1 m DL HP HL DP n mc HC Hn Hhl LDL LHP LDP HR0.
  open_ci HC.
  destruct HR0 as (P9 & P18 & P20 & P21 & P10 & P11 & P12 & P2 & P14 & P15 & P16 & P17 & P5 & P19 & P13).
  pose proof Hcf as (_ & HFf & _).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  - run 40%nat [true; true] [RVal (EApp1 0 (EVar 36))] L1P
        [S; T; SP; E; n; HL; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; STP t; 0; dsc_off t] FC DL HP DP BC.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - run 40%nat [true; false] [RVal (EApp1 0 (EVar 36))] L1P
        [S; T; SP; E; n; HL; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; STP t; 0; dsc_off t] FC DL HP DP BC.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - run 40%nat [false; false] [RVal (EApp1 0 (EVar 36)); RVal (EVar 37)] L1P
        [S; T; SP; E; n; HL; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; STP t; 0; dsc_off t] FC DL HP DP BC.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - run 40%nat [false; true] [RVal (EApp1 0 (EVar 36)); RVal (EVar 37)] L1P
        [S; T; SP; E; n; HL; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; STP t; 0; dsc_off t] FC DL HP DP BC.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

(* [comment removed for export] *)
Definition L1 (X : deflate_state) (n mc : Z) : deflate_state * Z :=
  build_tree_loop1 (Z.to_nat (E - n)) X t E n mc.

Lemma L1_step : forall DL HP HL DP n mc, 0 <= n < E ->
  L1 (V DL HP HL DP) n mc =
    if negb (arr_get FC n =? 0)
    then L1 (V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))) (n + 1) n
    else L1 (V (arr_set DL n (wrap16 0)) HP HL DP) (n + 1) mc.
Proof using .
  intros DL HP HL DP n mc Hn. unfold L1.
  replace (Z.to_nat (E - n)) with (Datatypes.S (Z.to_nat (E - (n + 1)))) by lia.
  cbn [build_tree_loop1]. replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
  autorewrite with btupd. reflexivity.
Qed.

Lemma L1_end : forall X mc, L1 X E mc = (X, mc).
Proof using . intros. unfold L1. replace (Z.to_nat (E - E)) with 0%nat by lia. reflexivity. Qed.

Lemma l1_loop : forall k n regs m1 m DL HP HL DP mc,
  E - n <= Z.of_nat k -> 0 <= n < E -> 0 <= HL <= n ->
  (mc = -1 /\ HL = 0 \/ 0 <= mc < n /\ 1 <= HL) ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  CI m1 m (V DL HP HL DP) -> L1REGS regs n mc ->
  exists R m' DL' HP' HL' DP' mc',
    L1 (V DL HP HL DP) n mc = (V DL' HP' HL' DP', mc')
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0xa0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0xd8)) : word) m' s6p_rom)
    /\ CI m1 m' (V DL' HP' HL' DP')
    /\ L1REGS R E mc'
    /\ 0 <= HL' <= E /\ arr_len DL' = tsize t /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ (mc' = -1 /\ HL' = 0 \/ 0 <= mc' < E /\ 1 <= HL')
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hsp RFC.
  induction k as [|k IH]; intros n regs m1 m DL HP HL DP mc Hk Hn Hhl Hinv LDL LHP LDP HC HR0; [lia|].
  pose proof tsize_elems as Hte.
  destruct (l1_step regs m1 m DL HP HL DP n mc HC Hn Hhl LDL LHP LDP HR0) as (R1 & m2 & Hms1 & HC1 & HR1 & Hfr1).
  rewrite L1_step by lia.
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; cbn [negb] in *;
    destruct (Z.eqb_spec (n + 1) E) as [CE|CE].
  - (* [comment removed for export] *)
    rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, (arr_set DL n (wrap16 0)), HP, HL, DP, mc.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 (arr_set DL n (wrap16 0)) HP HL DP mc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(rewrite arr_len_set; exact LDL) LHP LDP HC1 HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, DL, (arr_set HP (HL + 1) n), (HL + 1), (arr_set DP n (wrap8 0)), n.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite !arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 LDL ltac:(rewrite arr_len_set; exact LHP) ltac:(rewrite arr_len_set; exact LDP) HC1 HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Loop1.

End Walk.
End FXG.
