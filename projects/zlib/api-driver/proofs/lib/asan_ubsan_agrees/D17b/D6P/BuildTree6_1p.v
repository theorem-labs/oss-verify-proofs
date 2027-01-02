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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_1p () := KReplay.lz_vm "#%-<C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!t5_<BuildTreeLib7dsc_off!swl9BRT_startC:!syZ4D17b2DP5DPImg5psegs!tn_7BitsLib2BR!tb\8ZlibSpec6zmodel>!uj+Model6bt_upd!t,l<DeflateState7tree_fc!t+~_dl!t+zds_heap!t+y;!t+&_len!t0~eap_max!t0y8ds_depth!u7}bl_count!t0y:ds_opt!wJ}=ds_static!t2}8max_code!#4d`3D6P:TreesApi6p:call_frame!#4o^8DSLayout=p_pending_buf!#<;73and00!#93;2le!#9O<pow!tu_6MemRel;sub_franges!t:=sub!t:f6mapped!#?=8or00!w=h8dsl_SIZE!#@M9x!#@g39Datatypes6option00I!#@oZ6CatSim6msteps!#A`gmkst!{Oe6Segs6p7s6p_romC<!swc=!#<C'6_1p3FXG4Walk2CI!t&}X0!t&|6L1REGS!#EF?!#Ed@3!tj|3FRM!zr<4bool!|Ja9!#FJ$Tac6reg_inK!t;<list!#HF3!sF31K!t{A!#I-83and01!#7yjRod6pAtrees_rod_clear6p!#4ue9!s7$_out!{O}GB!twf>!tw+_refl!#Hdf3BRH!sng6BR!v_$!#8?f;dsl_scalars!swh:dsl_arrays!#@Nk9!#KD'9tree_len!t{i9dsl_pendAC!|c8notK!#;5B2!#P_pcells!z~f5!so%!wIu4toff!v4<3na!#59>!sE$1!tdv5tsize!t#l6ZIface7arr_getI!#:Y>0!wtf4cell!y_l8BRT_descI!#SN}id00!x7v:toff_!x<%!#Gy;mu!vK`8!#;'&3SDA!#;zo3R6pK!w;~id!#>^3!#b8+1!tH~_id02!t-~_id03!#7'78eq_ind_r!x`h;sdesc_!#5s`!xh79trod_ok!#A\`!zX-TP!soiEXP!#WSysd_extra_base!#WSysd_elems!u9}max_length!#Eh{;!u9$_range!t3}tsize!vL&!t3|!#jc%_val!t3|9SDA!vK~!t1%TP!t1&!#\-<t!}7h@!#ZW$_rod_apart!t@<>pow_pos_nonneg!#Yy7!#qV$!#^4<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uL$!#Zs=!#QJ$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#V|=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#XDA1!sxA=!sx0C!zN<4find!vDE!vgF7!~{h5tr_lo!sqlhi!sqh8tr_sdesc!u}E4C3!#~h$7tactics<f_equal_help!zuI!#FP,5Lists7ListDef6Forall02I!#Mx^!#`-$8sidecond!#Nna!st'c_deno!#8q_!#ap+3mkEC!#S:;app!t5i6NoVal!#>\|3stF!v/jF0'K!xco3!stf6region01!sr_!$-y,4e!#3r$!sto2!vTp5!stp1K!$7V?5Instr;branch_!sX$4!v:p!#:z6!#AH:2!#4iC5Psatz06!sOK2!tLN!tx7!#B0+3!#=:E6!#DP;7add_0!#SU`!$6~-ed!#wMd3rdn!#e?C1!$>,:?!s<26BvBase=bytes_le_to_Z!#`3e<cell_read_at!wh@1!wD<6modulo!sF=of_na!#JB<9mod_small!z6K5!sOK7!#>+D5!#=gH5!#=gB1!#<qe9scs!#<rn=!tj%_of_rev!szi7pins_ok!#K[<prod00I!#5=n0K!t<A1!#?P+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#S\<;le_preorder!v4<:comparison!uD>!sL/2!#4|jv!xhj8vb_goals!u[<3nat!#j`m;LmatchModel8pb!#X'%!uB^7TreeMem8hv!ss&!tyxwb!#Y~A=mod_pos_bound!#cQ~tra_bit!#GF|8s!$Dp&!zli3vf1!zmjf!zm&!#5Nirg!su$!#Nve!#HC&!#Ntf7flat_ok!#N%<snd!t6f6sok!t5@fst!#@[J>Riscv!sE+8store_ok!woi>symex_!s{+!#=u4;Zify!#8e+w_iff_rev!#b|2Peano2le!#`/7!sk/5mkrel!~M34Znat5Nat2Z6inj_le!$VA@;bv_unsigned!t?B7!u+&!sMB9and_morph!#t58!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#D{<to_na!#AVi8!~2&!#3%i;!z8&ound!#6o{4stC1!#Qze9sym_state!#USq9!#5xfsentry00K!srm1I!vSp!#7cf3run!z9j!uZ$!ti%!#7J;6!#xb$!$1p=N00!#4R@5bv_eq!#:Vfregs!#8Ba!xO+_r!$a[a!#=},changed!stjsr_pi!$=0`!u\&5sr_i!#=`ginv!w?i4s_pc!snf9mem!#RUd!vF+_log!#Z^[7CatExec6wbytes!#Z>RZ_to_le_!sc%!uD^!$A<4other!uNdD!~b%_!twl!$HP&@!$[?,_mono!utl<BRT!$fg+!s|umax!$969x!#Zt`!#t''B!$PE1_w!#c1_7RomRead<wr_ok_w!x2e!sw&:!sw%!#DA$!v066!$9n$!}\`!#bV$=!$+p%!|t'!#Et6eq_tra!#6;g6sr_get!u/f@cell_write!}H&!zOkB!t$-same_at!$+q';setoid_ring<Ring_polynom!#cK%!#Kg+!sP/:!#Gb$Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL6!sPL4!sPL3C!sPD>mk_monpol_lis!#hb<3o!#KJ=3eqb!#nJ<quotrem!x&E3Mon00!sNFPol!xP:!sN2eq!sLE:norm!xK%!zy_!#@r+:!$`q$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(*             speed (G01): E1/BuildTreeLib's frame_cells with the same-cell test b = a by `ring` first (cheap and
   context-free when it fails), then the write-other case, then the original lia same case as the fallback (an
   other-first order was slower, k1: 2.9 -> 4.2 s) *)
Local Ltac frame_cells_o :=
  repeat (first [ apply cell_write_same_at; [ring | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ]
                | apply cell_write_same_at; [lia | lia | cbn; lia] ]);
  try assumption.

(*             speed (G01,      (2)): frame_cells_o for the frame sentence after a walk, whose address side goals
   need the stack bound H: each lia first runs over H alone (clear - H), the full-context lia as the fallback *)
Local Ltac flia_h H := first [ (clear - H; lia) | lia ].
Local Ltac frame_cells_o_h H :=
  repeat (first [ apply cell_write_same_at; [ring | flia_h H | cbn; flia_h H]
                | apply cell_write_other;
                  [ | flia_h H | cbn; flia_h H | flia_h H
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; flia_h H
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; flia_h H ]
                | apply cell_write_same_at; [lia | lia | cbn; lia] ]);
  try assumption.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_BuildTree6_1p ()) [] "#<tup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gg0087S1Jp,1Sg008TS1Kp,1tO1O2S1LO1S1M!t-/2!t--!v#,N!t'-N!t'$S1O!t-$p,2sp!tq13!si-3O1!sa-!s7%!tk&p,2raO3g009eg00;8S1P!tE'!s%%1!s+1!s%2!sM/!tu&QO1S1RO1S!vT$!s$+S1T!s5/!s9%U!t:7!s/%TO1S1V!sW3W!tk:!sO4Xp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,1tp,3memp,4HBR0O=g00<ES1YQ1PQ1UQ1WQ!sk@3memg00=LS1Z!sy+g00>kS1[!s7+O2S1\g00@IS1]!s<0^g00AgS1_!s<$O1g00CES1`!s5,DgS1a!s5,FIS1b!s5,GhS1c!s5,IJS1d!s5,JkS1e!s5,LOS1f!tM0gO<S1hO;S1ip,3Hcfg00Mn!uf%!v5%!zi$OFS1jp,1pO1!v\+sp!wK1!wH%!}]$kO1S1l!wH%m!s,%nO7g00PYS1oQ1og00Q4S1pQ1n!zs%2S1qQ1p!s3$g00QPS1rQ1N!|i'!s%/!yv&sO1S!|I$1S1uO1S1vO2S1wO2S1xO2S1y!t5&mS1zp,1Fg00S<S1{!u0&nO2S1|Q1nO3S1}!sR%SYS1~!un%Q!sB'20!sB%TcS21Q1pQ!}u+U=S22O2S23Q1|O2!u4'p,1SO!s>$4Q!sX'Q!v[1O2S25!s[0!sG+!s`%6O2S27O2S28O2S29g00VKS2:Q1>Q1>Q2:!#57$VeS2;Q!#67%8!v%$2<O1S2=pB1000S2>Q2>!u6%WGS2?Q1Pg00XPS2@p,2fxf9!~}$<!x77!s+2!~U/kO1S2AO1S2B!|x+2C!}11!s;%DQ1EO3S2E!|7+YWS2FO5Q!tP'1!tP=!s%'!t%9G!t%&Hf0Q2FO5S2IO3!ub%ZhS2Jf0f0g00\DS2KO3S2L!sB%]`S2Mf1g00_@S2Ng00_^S2O!ym%3S2P!sM%`<S2Qf0f9O2Q1oQ1~f0!y%,R!w:$5O1S2SQ1?g00aYS2Tg00b9S2U!tF$cFS2VQ2S!#6~&N!t}&WQ!s=0BQ14O1!sB&X!sB4k!sB+Y!sB1!vw'Z!sY4R!sY+[!sB41Q1QO1S2\!sJ+]!sJ42Q!|i$2^!sJ+_!sJ4t!sB+`!sB49O1S2a!sE&b!tQ78O1S2c!si+d!sJ4l!sB+e!sB3!z5%f!sE&g!u47CO1S2hO1S2i!sM&j!tT7!yk$!sG&kg00cfS2lQ2SO1O3!s$=S2mO2g00dFS2!xz$o!#<Z,f1O2S2pQ1@f;f1O2O3!}>%i201rpB1120O2!s$'i212m1pB0121O2i221R!s3$2O2f0Q1yQ29!z8$}Q28Q!~Y/!~3'Q!~-$!|W+=Q!|t'!{u$Q!{u&Q!{_$Q!{>$Q!{9$=!{9%2RQ2SQ!u6+!u,%?!u,/!u$3!tz'!tu/!tl$1oQ20Q27!tuGA!tuKA!tu>C!tuR!tl%1oQ24Q26!tuGE!tuKE!tu>G!tuS4Q26g00dfS2qQ1i!#49$eAS2r!tZ%O1!s9%f`S2sg00gmS2!#@N'!sG$3S2uQ20O2S2vO2S2wfAQ2qQ!sg-2vp,4HRC0!s>$uQ20g00iIS2xQ!sr'O2f5O4O4O4Q2J!t,/Q1h!u}%1iQ2w!vfGJ!vfKJ!vf>L!zTS!tl$1o!um1!t}GN!t}KN!t}>P!xeS!tt01o!w\%!t}GR!t}KR!t}>T!t}SuQ20p,3HLbg00j[!#D[$!#G<-O4Q1o!s%$pQ2N!#AG$S2y!s5$3Q1wO2O2S2z!sK/!#A7,!s7$5!sM+{!u/$1!sc'!sM2!#BL+|!sr$zp,1F!#C&%!#8_%!#8Z$}O1S2~O2!s;$8O1S30!{1&!sY6!#?m2!s2+HO1S31O1S32O1S33O1S34O!s7$5!#@''2Q1N!t&A1Q!sU1B!#G^$36O3!sZ+!#D`03!wU%S37O2S38O2S39!y8GW!y8KW!y8>Y!y8SzQ39!st${Q3!#:[G[!tuK[!tu>]!tuS!tl$1oQ2|Q3!#:[G_!tuK_!tu>a!tuS|Q37g00kc!#QIMQ1hfFO<!#8}$lnS3:!sc1!#7z$!s^%Q1hO8S3;!sS%n?S3<Q1P!sJ,Q1hO4S3=!sF%oOS3>Q1hO1S3?!s9$10l!sV/p!sV&@!ux$s!tw03!#:B$3AQ1oQ!#N&&!t2$22O3S3B!s>/!{j4S3CQ1=g012;S3DQ1?Q2=!t%&f0O1g012TS3EQ2<O1S3FO3O1Q!sN,3memf1O1Q!s@%!#By&31x!wK$3S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!xB%3;Q3M!yCGd!yCKd!yC>f!yCR!tl%1oQ3=Q3L!tuGh!tuKh!tu>j!tuS!tl$1oQ3?Q3K!tuGl!tuKl!tu>n!tuS!tl$1oQ3@Q3J!tuGp!tuKp!tu>r!tuS!tl$1oQ3AQ3I!tuGt!tuKt!tu>v!tuS!tl$1oQ3BQ3H!tuGx!tuKx!tu>z!tuS!tl$1oQ3CQ3G!tuG|!tuK|!tu>~!tuSCQ3Gg0136!#8eI!#cu/Q1\Q1^Q!#bU'Q!#bP'Q!#bK'Q!#bF'Q!#bA'Q!#b<'Q!#b7'Q1gfcOG!#8Z$4IS3N!#8]'!#^l'15RS3O!#ic'3PQ36g016jS3QQ3Qg017IS3R!#B%$Sg017hS3T!sV%g019AS3Ug01:YS3VQ1\O2O7S3W!wl$!t<0Q3PQ1NO2S3XQ36Q3SQ!sl'Q3UQ3VQ1^!sb%Y!sb5!#D/7!#C7'!#\q43ZO2S3[!t6$Q!s%$SO1S3\O1S3]!#Ve&!#]a,2c!sa,^!s,%_!td'!wN'!tk%`!tkD!#kC11Q2h!t',aO1S3b!s6,cO2S3d!sd$3O1!tx$RO1Q!tL,b!tL0e!v9M1Q!#G/$fO1S3g!v<-2Q1NQ3SQ2a!t2'c!t20h!yD%;7S3i!u]A2Q3a!t#,S3jO2S3kQ3]!zq,O5S3l!u'$!sr?2Q!v2/mO2S3n!sm$a!sm-o!smF!w=+3!#hY$3p!uo0!xz&!s%%]O1S3qO1S3rO1S3sO1S3t!|S,O5S3u!tAG!u6%4!t7-!t9$t!}<,O5S3v!sn2Q1LQ30O2!u]$gO5S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40!#@{%WQ4!#Q@Fp+01B!#5\I!sR$!#5_<p+01D!#5bR!tu$1oQ3YQ3~!t~JF!t~NF!t~AH!t~S!tu$1oQ3`Q3}!t~JJ!t~NJ!t~A!#YGR!tu%1oQ3eQ3|!t~JN!t~NN!t~A!#YHR!tu%1oQ3hQ3{!t~JR!t~NR!t~A!#YIR!tu%1oQ3lQ3z!t~JV!t~NV!t~AX!t~S!tu$1oQ3oQ3y!t~JZ!t~NZ!t~A\!t~S!tu$1oQ3uQ3x!t~J^!t~N^!t~A`!t~S!tu$1oQ3vQ3w!t~Jb!t~Nb!t~Ad!t~SvQ3wg01<?!#Eb~!#EbIp+01IOGQ!#<D2LQ3tQ3PO5S41!#;n52aO2S42Q3tg01=QS43Q3Vp,1t!uF+i241tn0112400030!s#$S44O5S45!vo%41Q45!wvJg!wvNg!wvAi!wvR!tu$!uR$43Q43g01?1S46f0O1Q!#eh$!#Ba12\O1S47!#Au'48Q3Of0!#Co$!sW%J!s8&g01@OS49Q36Q3T!sJ%O2!#Aw8!s+&HO1S4:!#@j/!t3$;!t+,!#F9&!sw&Q1p!s2&Q3_!u_'!v4&!v1%k!#x<&I!#x2$4<O2Q1G!#B;'Kf1!th$1O3Q!$1cOQ!$1^%f2Q!$1W%f!tJ$]!s2-!{0if!sx+O<O;Q!#`Q@!tc&3!tc+3!tc-3!tct3!tc$8Q!#aa3!tV&4!tV+4!tV-4!tVt4!tV$4Q3>!tI+5!tI+5!tI-5!tIt5!tI$1!#M@63Of6!#Ho$!#Q9%f6!#Q7+!tk&6!zs$7!#Qv2!sh,7!#ma&!sm-7!sm,!uN&7!sm'i!sm71Kf8!tW%!#I|&!u3&8O2O5!#K<7Kf9!#Jz'!tZ+!s9$!sW4!sZ-:!sZ$2a!s_%43Q3Vf:!zk+!#632O5Q1?Q3Vg01@lS4=g01B5S4>f;O2!sc&;!sc=3i253CsdpB1125i264Cdyn!s4$6i273Cmc!s3$7i283CDL!s3$8i293CFC!s3$9i2:3HT!s@%:i2;3Ha!$'#$;i2<3Hs!sg%<i2=2HB!s2$=i2>3P11!s3$>i2?3HttpB212?f0Q46g01CFS4?O!#6@&48Q3OQ4?!#5z2!s9$Q!#5v&!sG&O2Q!#5D7!sf+p!s3'!#5F:jQ4<O2S4@!#5;/!sf&S4A!#5?\Q4?!zs'Q4?O2S4B!z<'!s6&C!|hq!s|&DO<S4E!#5OB4E!#4454E!~q%4E!}V;!v7+F!|k+!v}&!|l$4B!}R74F!}E1!sX0C!}=74A!}0+4D!|N24A!|9$F!|e54A!|X+1UO5g01DfS4G!~U$U!#=_%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!zp%!zn%E@S4H!zn3H!zn5H!zn0H!znAH!zn/H!zn7!za4!sY$S4I!za_H!za,HO2S4J!za,!s6$K!zas!s|$LO<S4M!zaDM!za7M!za&M!za=!v7&N!z/-H!z/,J!za8N!za3!sX-K!za8I!za,L!za3I!za$N!za6I!za,WO5Q!z\&W!z\mF`S4O!z\3O!z\5O!z\0O!z\AO!z\/O!z\H!sY$S4P!z\_O!z\,OO2S4Q!z\,!s6$R!z\s!s|$SO<S4T!z\DT!z\7T!z\&T!z\=!v7&U!z&-O!z&,Q!z\8U!z\3!sX-R!z\8P!z\,S!z\3P!z\$U!z\6P!z\,X!z\,X!z\g!#?u%103010101p+0!#Q&$OftfpflfWfSf6f2f1O:i2@2t0!s^$@!#A$$Q4=Q4>!$SD%4VQ44O3g01H@S4W!sE$4Q3V!u\12Q3tf0O5i2A1z!tX$Af1Q4Vf0O6!sP5Q4VO5g01H^Q4>!sB+g01IoS4Xp+01L!tL$6Q!#R~14V!#RY$KF!to-YO5S4Z!sQ31J!sT$!w^$tg01LO!sY+O5S4[!sV9!wX%]g01MX!#rg%5S4\!sS:iO2S4]!sV%O<S4^!sY,_!sV61BQ1SO1S4`O2S4a!s^%P[!s[,bO2S4cO2S4dO2S4e!~}%4ZQ4e!#T^In!#T^MnO!#T^>20!#T^R!tu$1oQ4[Q4d!t~I22!t~M22!t~A4!t~S!tu$1oQ4\Q4c!t~J6!t~N6!t~A8!t~S!tu$1oQ4_Q4b!t~J:!t~N:!t~A<!t~S_Q4bp,3HspQ1yp,3HttQ!#;o,!#|V'4fQ!#;s,!#{O%!#;t&!sL'!#;u:!sF'!#;v$!#|4&_O2S4gO2O2S4hO2g01R?!sa&2fQ!}^+2S4i!t^$!s7&Q1BQ3^O1S4jO2S4k!s`$Sd!#5l%!t,+1JQ49Q1N!so-!t`'O2O3g01UI!u`';Q!$iu,4l!u3$K!t<,!#v5+!#wF'S4mO2S4n!tK$Vn!uh'UQ4VO2S4!s}%!#8w$S4p!sL$XQ!uS'NQ4YO2S4qg01Z4S4rQ4YQ!$bD+:O1S4sO2S4tO2S4u!sd$ZPS4v!#7/-!#?=$!$DS3!#|&/1S4wQ!#7R$dfyg01[fS4x!t6$vO2S4yQ4rQ2!#Co$S4z!tk&1vO2!s?'wO2!yb+000S4{!sK'!sY$|g01\NS4}g01\jS4~!t&%f1O3pB0000i2B2Ha!z/$BS50Q4|Q4}!si'!t'/!sF$1Q1Ei2C6__sat1pB212Ci2D!s6%2!s6$DS52Q4}p-0Q3VQ2lg01]NS53O1g01^:S54Q!s3'ZS55Q3Vf1O2S56g01_8S57Q3V!sE$_VS58g01`:S59!s;'`eS5:g01aDS5;Q5;g01adS5<g01bDS5=Q!sQ&Q5:Q!sG$Q!sB%hS5>!sB:cLS5!#WH%d7S5@!u,$NO2S5Ag01dZS5Bg01eAS5CQ3VQ13O2S5DO4g01edS5EO7S5Fg01fDS5G!t27f3O6S5HO7S5IQ3EQ5;O1Q5FO8g01fh!sX,<O2S5Jg01gJf0f2Q4GQ2Tg01h<S5KO2S5LQ1?!s9&\f0f2O2Q5KO3dg01iH!u,%f1O3O4S5Mi2E4__ff!wZ$Ei2F8__varmap!s8$Fi2G5__wi!#X#$Gi2H4__x!$\S$Hi2I4__p!s4%IS5N!x<&!|,'f0O2S5O!x#%P!s:&!s3$Q!yF-H!s+$IS5Rf0!#4G$!#EG$wO2S5S!yt$S5Tp,1Sp+01]O3i2J7__arith!td$Ji2K;liafast_de!u0%KQ!yv1!yd$Q!yl&Q56Q!yX&Q58!wS7Q!y:9Q5HQ!y89Q!y3'igS5UQ3VQ5DQ!y<%!u@%VO3S5WQ!y<$jJS5X!sJ$!sG$!}:$5YQ10Q1uO1O3S5ZO4Q!yJ%[O7S5\!y#,!tL>Q!t-$Q!t%&YQ1<O3S5]!sq&O8Q5JQ5M!xY%!xM%!xD%!x<%!x4%!x1+f!$n$%f0!u7&^!wQ&_O2S5`!sC&1!sC&a!#5N,;O1S5bO2S5c!~w0!xW&f0Q2y!x=-!x2%!w{%O:Q1!$TJ&5Sg01jmS5dQ4>O1O2!s>%g01l8S5e!s;$p,1S!#:,$4w!}D&fO2!sQ'!si%mCS5g!si0Q1JQ!s9&!#6x,SO1S5hO1O1S5iO2S5j!t+&!sy%O2Q!#7_0!$l+$!#7=%ep+01`!z2z!xa@!yX%nO2S5k!xl$D!yQ+lQ!#3U$m!yTJA!z\%nQS5n!{$'kO3S5o!yYY!w1$n!~d%p!~W%q!#9&&{f1!u+&r!y;:1x!$uT%3HspO3S5s!y@/S5t!~@~!~@=!v3$BQ!}W-uO7S5v!w%J!~x%o!vv&w!sq$!}W'S5x!}ZWf0!}O&yO2S5z!{F'r!v}&{Q5cO2S5|!w'9q!w'2}!w'1~!}H/1J!$t`%2S60Q!}N2Q!}I&!$y|&Q1n!}H%61!}H-60Q!}C35j!sY%!sN%O2Q4WQ1=!%,S+!s3$?Q1=f0Q1GQ60O1S62O3i2L1b!v/$Lg01o4S63!v4$=Q1G!sd'Q60!#UA&!$z`%Q1GO2S64!yS%!yPC!xwAg01oQS65Q5w!x1&!x+A!tV$?Q3Vf0!vj${f0!vl&6!s-&7O3!wg%f0!ut&!#5t/8!#J<%DQ2WO2p+02AO6!#lc-2DQ1OO2Q62O3g0208S68g020YS69g021gS6:!#UY,233S6;p+02Eg024=!v,$V!$$t$S!s0%Q3P!s/&1|!s/&!#I7'!s5%2N!s/~!s/24!tn&Q4Y!sA3!#I_'2l!wx$!$vr>!s$/S6<g024ZS6=O3S6>g025gS6?!$,Z4!#_Y4O5S6@g027DS6AO4S6BO3S6Cg028NS6Dg029\S6Eg02:hS6Fg02<6S6G!$CW0!s%_tO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`Q!uA_!sj%aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1O2S6tQ2NQ4`O3S6uQ6EQ6GQ!t>%vQ2~!%&\$6wO2S6xQ2VQ!|4$=DS6yQ!s`%3t!sX$!tu$zO4S6{!sM%Q!sH&a!sH'!tL$|O4S6}!sH'D!t>$|!tO,~Q!t9$70!sj-|!t4-qO1S71O4S72!sH1iQ3]!sH$cO1S73O4S74!t}+>RQ2ng02?`g02@RS75Q2NO1Q!sN%6Q2lQ69O1O3S77O3S78O3S79O3S7:O3S7;O3S7<Q!#bK$1L!|b$!#8<'LQ4`O2S7=!#8J%2~O2S7>!#8/$60f0O2S7?!#W0%A!#6R+!s%%2VQ53g02A`S7@g02BLS7AQ3Vg02C5S7B!sM$\O2S7CQ!s?$Q!s:&SO2S7D!s4'!$Pk$O2S7E!}g$7Fg02C^S7GO2S7H!t5%Q7@!sj1]O2S7I!s:'!ss+RO2S7JO3S7KO3S7LQ!sl%M!sl'!s/+H!s8=H!sSF!s\e!#:5$O!#4qE!#:Y&g02DJS7NQ3VQ!#S9$2O2S7Of1!s5&3O2S7PO4S7Q!#ATXg02DhS7R!#E~U!#A0$!#E-$!#S$$!%<$%2S7S!#AF$7T!s-&UQ5B!#FX&B!$7},!$8=4!s%'2A!$8;2!#Y3,7VO2S7W!#=:&!u5X!t[/2!$9c,1!$9r2!%9x+!tV5XO2S7YQ5BQ7T!#>p'!tE@!#II$A!#DP&7ZO7O7S7[!u;X!vv0UO2S7\!v2`!xA$7\!sx&5iO2S7]O3S7^!uY1!u+'_O7S7`!#GP+!#HfO!tpXW!tW$!xh`!wv%!#Ml'!t?BV!wv2a!up%b!u5_!wk`!wR%!u5,!t`'cO7S7d!wRZ!|9F4;O2S7e!tK$!~M%2!~M+f!v=+g!u3Bf!zo,4mO2S7h!sa+iO7!u4C!w:^!}UI7S!#Sx07jO7S7k!tf+!#6#]!#\1&7fO3S7l!u{'`O2S7mO3S7n!tI$!}9%T!sE&!#=5$oO3S7p!u7I!~p$7l!sS&O7O8!s$%!#L7@i2M4__x!#>5$Mi2N4__x3!s4$NQ!#>='!#PF/{f2!#LR$7q!s-&rQ7V!#Ok'7XQ7q!#Ok'S7s!s>'rQ1U!#ZV-1U!#3o%t!sW1uO2S7v!#\+,a!t,1f1!#Zh'S7w!sK,!t+-7t!sK0xO2S7y!#mq'!#<'$zQ1pf3!zK&{!tg-f3!#^H$7|Q1{f5!uZ&}O2Q1pf5f3!#Rb,1JQ1Jf4f5O2S7~!xB$!vA&!#Om%80!x8$!#SM%JQ8!#P5$Q7!s;$!#l6-!s+2!#U0&M!s+$N!#PS%!#M1'p,1Sf3f4f7!#x0$7!#Pk-!#Cv%2NO2S81g02ELS82Q1LO1S83O6!u3+g02EmS84Q6BQ6tO2S85!u:+!s<&vO2S86!zM%87!u>,!uV'8!s4$5!t;$O2O2eQ!#QM,!sh$xO4eQ68Q69Q6CQ6{Q7;!#Ey0:Q54!%&u$89Q8!%Eo$?Q2;Q89O1S8:g02G7S8;!#`=,G!%'2$tO4g02H=S8<Q89f0O2S8=O3S8>!$Dq&2H_S8?!$Or$PO3O2i2O2bs!{F$O!#Fk&g02I\S8@!t/-!$Uf%Q3PfN!t|&3PQ!#UK&Q3Pf0O3!#GQ5!#W$2!#CH$7Of1g02JlS8A!}v$O4S8B!#WBH7lQ65!~6,!#\CEM!}k'!sf$1Jf0f1O2S8CQ8C!#W;&!yr%f0!#y/'!#dO$S8D!y_/g02KJS8EQ3P!#g;%49Q30g02KjS8F!#Qk$8G!|s$8HO2g02LJS8IQ3PQ8H!#`c/!#Jh0!#IY26HO2!#Ij0!zL$JQ7JO3O3!#IP$8K!sc93s!sc'g02LmS8L!s1%M!tA%6O2S8M!sR'rO2S8NO3Q7K!t$-O!t$&!s/+!tn3J!tn+8J!s@'E!tl$S8P!so-Q!so'Q!sx3!t%5!sp,C!u^1R!skE!sJ,R!sJjK!sJ=K!t:~!t:6!#MDL!s$G!}A3!#Mi,4O2f2Q!}I+f1Q7PO4S8S!#MhB!#FxD!#Bn~48O2Q5BQ!#B[+8T!suY!#?Y$fg02N?S8U!t1,!|C%!#OE'7O2S8W!vl%BQ7e!tF+X!#oO^!$+$&S8YQ5BQ8!#IR&S8ZQ!#|F96O6S8[O7O7!#DaD!thXk!uW$S!tX+\!#DdG!#mX'8]!tf]FQ5[O7S8^!yrD!#El+!uZXA!#DW/S8_!#9wBg02NbS8`!#oF+!#E4+!#E8D!#:2$!#E$$i2P4__x4!s4$P!#oi/!s%+7vQ!#C2+8f3O2S8a!$4X'f3!$4Q$f5O!$4J&S8b!$4M0f5O2S8c!$_+%!$4j'n!s>%dQ1pf!%Oi$S8e!sE+2Nf4O2S8f!t6&4Q4wO2!sM&g!#DM-5!#DM$8hQ1{f7Q1n!#Cf%f7!tc&!$2r'1Jf6f!|K$i!$16$8iQ5c!#D$A!#D4=!s+$P!#rP'4g!$5r'!#DL$!#=c-f3f4f:f;p+01`!#DS$;!#n@/3O6O8Q81Q!#DA$:Q!#B\-8:Q!#BO0!#DA&;p+02FQ6>Q6@Q6AO4S8j!#Dj%k!#D3$!#Bv$Q8=O3!#?i%!#B_%84Q8jQ6zO2O3!#BY%O!#D_6{!#D_0}Q7:Q!#B{-!$FI&Q4VfK!#B{%4!#A$,4V!#B{6!#rz\Q65!#V3-!{R?S8l!tV+f0!tU%1!s>$mf0Q4V!#rc0Q8EQ4VQ8HO2Q8I!s1%!u#I!#5Hl7\!#RV08n!v,D!#\g+XO2!s^+oO7S8p!#4HCF!t,D!#3n0S8q!#3gB!tY$!$=C%!#Iz$r!#|:%XO2S8s!}H%5QQ4rf1!}6&S8t!|s/!wc$f6O2!|06!|$HkQ2a!{bF|O2S8u!{eA}!{e070Q79!{K0!#46$4aQ7>O2Q!#ky2p-0!#6O/!#B5$!#EJ+N!#EJ,EO!#EJ+v!#B_&!s/=!sk6I!#F70w!sP3!#HC%qO2S8xQ7L!sP&!t$'!sV48xQ7F!sK+!#D78!#Mr5!s1'Pf3!#CU+O4!|>[!#?b85O6S8yQ!#jPb7f!#j8$8z!s-&{!#aPj8z!sj+Z!#AY_8[!u\_!#Da$4O2S8|Q5VO3S8}!uYl|!sj+a!uYI!#4A-!#b9l!uH%!w7,!u1Af!u10!u&-!w+^DQ7mO3S8~!#ar+8zQ7oO3S90!teH!z7%!#8H'!#agJ!#CU-!#CG$i2Q4__p!#45$Q!#4/21of3!#`2&{!#`20Q5r!$2K-1of5!sB'|!#`\13!$<k-!#8;'!#BV%2!#:$$!sU'!#Bw$4!#Bw,4!#Bw%!#CI'4!#]}'7}!#`/07}!s^$f4O!#`-O!#Br$!s+$Qf0!uf'S!#c?0!$?'/S91!s?&60!#dm1!$5Z,S92!$ec$2spQ4Vf3f4f6!#CT$9!#?1/!$^X%NO2S93Q82Q4VO1S94!#`|,!#`a&|O2S9!#`w%!#`a&!#`V$9!#`V=70!#:602Q78!#:60!#;n,!#_g&!#;E&4Y!#;:-!#:N%!#CZ/VQ3tQ4YQ4YfG!s}'YQ!#CZ+Y!#CZ38lQ!#B4$Y!#B45Y!#B4+Y!#B4y!#@XH!$HO'0Q1:O1O3!#Ag&96O7S9!~j,!#@vK5OQ4rf0Q4tO2S98O2Q!#@Z4Yf5!#@Z793Q!y%%!#@bFu!#IFG71!#IFA72!yO14Q77!xj1]Q3]!$9A+!s/'f!#gM&!s@+!x|,!sI'!y&<!$[g&!y05!$\a'!#cV+Q8F!%SS$99!}&%:!yQ&!sR'9:!#He~!#He6!#rc%f!#[0$!#Hm+9;!#HmL4j!#Hm+9<!#9m,97!#GyL2ff0O2S9=!#Gy$4jO2S9>!#Gy04t!#6'/!zB&!wj'9!#G|\uQ2i!z@%]!z@?3!z@C4!z@1!$5_'!$JUx9;!$N'$9?!#?a+!wz@AQ8`!#<w,!$MpQ9=f1O2S9@!$`o$f1O!$M[84k!wZ/!$Sr/Q4r!#8k%!$9$%O2!s6'3!#8[86O4eg02OI!vr%O2O6!s$/g02OjS9A!s[0!$:f%xQ7<O3O4S9BeQ9Bg02Q7!s?$!t1-8jO3!sV&76!s/'!$;-%Q!$;Y'!$<++!$<W'!$=&'x!$;3+!s$/S9Cf0O4Q!ti/8jQ9CO4S9DeQ9DQ2qQ!$Gm-GQ2ZO2S9EQ!&Sl-o!sJ24<O2S9FQ1MO3S9G!sG52WO2S9HQ62O3S9IQ4}O2S9J!$I1$FQ2qQ9GQ9Jp+02E!s4$IQ4}f2Q1E!&5C%!sx+!tX$!#Z&+G!#Z&-9KQ6`!%EO&!sW+F!sW&9KQ6t!sD4H!sD-FQ6vQ75Q1nO!yj$L!sT&4}!#>T$S9MeQ9Meg02RKQ9K!uR&Vg02SYS9N!#q/$T9S9OO2S9Pg02UGS9QQ3VQ9OQ1DQ6`O!x6$9PQ!s=,IQ6t!s=6NQ9LO4Q2lQ9P!x7'S9RO3S9SeQ9S!wq$oQ2yQ4r!$jZ7!s%~!s%g;O1S9TO1S9U!$8g'9!&U|'S9WO1!s$AS9X!sIC!s$AS9YO1S9!{G$!&-|%!#cC'3PO2S9\Q4rQ3PQ!sJ%]O2S9^!sM01|O2S9_Q4rQ1|!sM&`O2S9a!sM0!$rZ,9bQ4r!$rZ/!v-&!$<+$l!tk,cO1S9dO2S9eO2S9f!sx0!#Fj$g!$o=&!sl$9c!s_%hO2S9iO2S9jQ1oQ!s+A1oQ!sm/9WO1S9kO2S9lO2S9m!sG$!s+4!s\212Q9Y!tK%nO2S9oO2S9p!sL$p!u,04VO2S9q!uy$V!vN&rO2S9s!sM&4!sB%Y!tZ$XO1S9tO2S9uO2S9v!tH3!sf%wO2S9x!t50!$uT,9y!wc$!$uT6!w9%3f!y&1zO2S9{O2S9|!#4V%!s'$~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2Q2qQ2yQ9[!#B>%5NQ5Rf0Q!$lS+c!#:H1!#=Ha!$j\J!#I3$@Q3!wi&:@!#B$&:A!#=7O5`!#AZ$!sl%B!#=07!$iz+!ud2O4Q2qQ9^Q:?!s/$\Q9]!#`u-!s%+Q!$&=;CQ8P!#`-&:C!sE&!s/9!#_U0S:D!#_P+!$JBYQ7[Q8yO7S:E!#\yY7bQ8[O7S:F!#]bZT!#`^:7O6S:G!#^c\\!t#;8O6S:H!#xW_!t#99O6S:I!t#-8_O8O8S:J!#ZWX!s+$Qi2R4__p!#M_$Ri2S4__p!#wH$Si2T4__p!%:r$T!z3<1oQ7sf!~j$K!s3$wf!~m$LQ1oQ8af7!#9Q$8d!&]I&8ff;!#Vw$!#u|$5f6O2S:M!#Yi0S:N!#YrR!s+$R!s+$S!s+$Tf0Q5TQ1xQ4h!#Z5+!#\K/!#Z50:O!#Z5+!#]D0!#Z5-:P!#vp56f7f=f>!~#%=!#4e7!va<!}q6!$WX&8L!s+$MQ7CO3Q!$35-:!$2?&!s/9!~/1!~++!$-^D!#g>=_!{>\:GQ7c!sd]H!td<!$,[;8ZQ:I!$+[`!}?9:O6Q!$'q^!s|9;O6Q5[!s|/!#g|?lQ8`Q!#:6'!$&lV!s+$P!~j/!~b%!~Z%!~R%i2U4__p!%FN$U!{$B1of4Q7u!#fJ$6Q7!&;@$f8!~Q$b!s+$cf9O!#fm';Q!$&_%f=Q8g!$%Y$:MQ9Z!$%WE!$%Q=!~i;!s+$Uf0Q2yQ1qQ4gQ4fQ91Q92!$%~>!~40?!#=55aQ:>!s/$_Q9`Q!$z'd!$y7Jo!xo2!#?|NzQ4rQ5r!w11!#?z'Q!$xJ0!u^&fQ:=!s/$bQ9e!u[b!#Xj-F!u1P9@Q!%2R6!#X/1<!#Dep!}~:HQ!#_>/!#E%Ld!#`$'!$}}T9>!|7$f1!sm$!v$9i!v$<!x:&jQ:<!s/$gQ9ig02Ug!t-$pg02VU!s1+WJO3Q2NO4S:RQ4Gg02Wog02XUO2S:SO4S:T!st';Q!s2,:!s2-9!s2-8!s2-7!s2'mQ:6!tX'lQ:RQ!t#%U!sC'5Q!s2,4!s2-3!s2'pQ:2!sg'o!sg,V!sC'1Q!s2&sQ:0!s/$qQ9r!y$y8nQ5!#D$/!{BJS:W!#`_+8r!$V{$!%:x6:Xf0Q4pQ4V!#`R3!{I{8oO7S:Y!uJ+!#LoQ!zr$8sO2S:ZQ!#Lo94o!uG6!zh&vQ9~Q2qQ4qQ9u!#P514uQ4Yf8!~J~!~J06!~JXtO2S:[!~M]8!~M+t!~M;q!u}6!v]&xQ9}!|+'w!|+'!s7$|Q4!s@%yQ9{!vSz!#@O?e!#oA/!|GY!|D,!$`$$0O2!|K<f0Q4n!#XV'f:!yM~!yM/!#qfE!$iB'!ywXz!#9C]!#r3$mO2!y{+z!y{;l!vY<O4!#hu'!s$E!#]<-g02Y;S:\!#iA%H!#iA-:]Q6_O2S:^!#DF%^Q9Z!#Dg%!#]}+:\Q:]Q6aO2S:_!sO&_!sO>bO2S:`!sO&`!sO>cO2S:a!sO&a!#=H$!sO8dO2S:b!sO&bQ9h!sO;eO2S:c!sO&c!sO>fO2S:d!sO&d!sO>gO2S:e!sO&e!sO>hO2S:f!sO&f!sO>iO2S:!#HW&g!sO>jO2S:h!sO&hQ9k!sO;kO2S:!$L+%:i!sO>lO2S:j!sO&j!sO>mO2S:k!sO&k!sO>nO2S:l!sO&lQ9n!sO;oO2S:m!sO&m!sO>pO2S:n!sO&n!yT>qO2S:o!sO&oQ9t!sO;rO2S:p!sO&p!sx>sO2S:q!sO&q!~S%2!#qN'!s$ES:reQ:reg02ZEQ:]Q2VQ9Ng02[TS:sQ3VO2S:tQ9QQ!s4$Q6!|T$4S:uQ2VQ!s@0a!s@&v!s@4b!s@&w!s@4cQ9dO4S:x!s@4!{G$4S:y!s@4e!s@&z!s@4f!s@&{!s@4g!s@&|!s@4h!s@&}!s@4i!s@&~!s@4!zE$4S;0!s@4k!s@&1!s@4l!s@&2!s@4m!s@&3!s@4nQ9nO4S;4!s@4o!s@&5!s@4!yC$4S;6!s@4qQ9tO4S;7!s@4r!sZ&8!s@4sQ9zO4S;9Q2lQ:tO1S;:!#|$0!s$=S;;O2S;<eQ;<Q2qQ!$+j+NQ!%A3HQ3Rf0O7S;=!{G%;=!~5&S;>pB1123Q1o!s~X!%8?$!t'%?!t'&?!t'+@!t'%S;A!t-[S!t%%B!t%&B!%~2%S;C!t%'D!t%[\!t%%E!t%&EQ1BQ9UO1S;F!t1%G!t1'H!t1[]!t1%I!t1&I!v7+J!t%'K!t%[q!t%%L!t%&L!#5Z%S;M!t%'N!t%[r!t%%O!t%&O!u++P!t%'Q!#te$;RO2S;SO2S;TO2S;UO2S;VO2!$$4$\3S;WQ1\f0O2Q;>epB0123Q2qQ;AQ;VQ3VQ;WQ1^!sF%@!sF/DQ;U!sk%]Q!t|,!sO%C!sO/HQ;T!sO%^^!uC,!sO%G!sO/KQ;S!t@'c!sM0J!sM/NQ;R!sv%`<!&$i$g02`c!#Bu%0O3Q9tQ1EQ4}!#FA3!$R6%!#FF+!$3YD!#K|'!#E+:Q!#y{%tO2f!&#p$Ji2V7!%do%!s7$VO3Q;M!u:/Q!$;O%;Wg02bG!u\%P!sH'!#Dw2!y;2g02ciS;X!#D`%J!#D`-;Y!#3N$3S;Z!y2&Z!y2&!#3K8;XQ;Y!#3&,3S;[!s_&[!s_GS!sZ%\!sZ&\!~[&!sZ@\!sZ%]!sZ&]Q!~+%!sZ@]!sZ%!#G/%;^!tjGq!sZ%!#G:%;_!}6&!sZ@r!sZ%!#GE%;`!t61!#?R2S;aeQ;aeg02e!$3S&I!wV-!#9Z23RQ9k!s=6!&rO%!sB8SQ3_!s=6\Q;F!s=6]!sk9!#;V$!s=4r!sT%!#;-32S;beQ;bQ2qg02fCS;c!$8:+;YQ9Qg02gQS;dQ2TQ6wQ2nO4S;eO4S;fQ1oQ!sV4Q!sQ&u!sQ&gO4S;h!sQ@~!sQ&iO4S;j!sQ@EQ6`Q3jQ3cO3S;k!s_&lO4S;m!s_Cv!$+</!&xR,;n!%R/$;oQ5KO4S;pO4S;q!svH9TO1S;rQ;!sg$s!sg&tO4S;u!t_Q1t!t_,vQ;rO3S;w!sv&xO4S;y!uWR!&zx$;z!s,%{Q;vO3S;|!sy&}O4S;~!syN!&\c&S<0Q;{O3S<1!sq%<2O4S<3!sqE5iQ<0O3S<4!s_&5O4S<6!tRO!&]2%S<7Q5iO3S<8!sq&9O4S<:!sqK2}!sl%;Q<7O3S<<!sl&=O4S<>!slImO1S<?Q<;O3S<@!sg&AO4S<B!v%FbQ<?O3S<C!s_&DO4S<E!tHH;zO1S<FQ5bO3S<G!sg&HO4S<I!sgH5hO1S<JQ<FO3S<K!sg&LO4S<M!sgE2~Q<JO3S<N!s_&OO4S<P!}mImO3S<Q!s_&RO4S<S!s_Fm!~N%<T!s_&UO4S<V!#A-$<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<g!$6h$!#8{$7>O2S<hQ!%kI%!sV$i!#^|b!%s^N!%oa+7oO3S<j!$6Y&<k!#k4I<l!#u^&!%sK'JQ5r!%?L$<mO2S<n!#kC5<oQ!%s@1<pQ5~!#]j%!sn'84Q;Y!%@G$<q!sy&rO2S<sQ!$_,$<!%F5$!vY&tO2eg02h]S<u!s_$wO2eQ2Tp-0g02ihS<v!xh&;eO3g02jES<w!y2/g02kOS<x!sM-S<yO4Q!sw%<yO2n01!&]6$20101eQ;feQ2qQ;hQ<g!%AC/!$[f$1pQ7=!tn&z!$Rw%A!xp,1LO2Q<z!$9@A!$8NO!$8/D!$7h[7gQ!$7M/!$5D`!s+$!$%X/!uw=KQ!$4p$7zf7O2Q!$4<pnQ:OQ!$3M&!%He/8f9f<f@p+01e!$3ME!wxZ!#uX:y!$2B^8[!$2B_GQ!%TzF!$3$<!$1J]:I!$12N!%Sx$]!$12b!zRU1of3!$0p'5!$0p'7Q7{!s0%9!$0a';!$0a$!#4b$:M!$l^$!&0V/!s+;!{8S!$0]%l!$0Z$!{8PO4!%3H'!#7&5tO2S<{!$nR%!#6|&{!u@,O2e!#5{%6u!#6t'Q!#6o+gO3Q!#6j0Q!#6e+gO3S<|!#6e+|!#6e5h!#6e$jQ<f!%3/0!#6e&4a!#6e%}!#6e-9qQ<}!#{2%:WQ!#~3,;!#tco!#}l,!$x9@~!zn2!#smM:Z!w?%f1!yX6!#~C4;!#sa3!$n2&!xN6|O2S<~!xN2~!xN8~!xN7i!xN?iO3S=0!xN+=0!xN6j!xN%mQ<e!#;e+3kO2S=1Q1pQ3d!xM%=2!#AWbI!#AWU!&>4&3jO2S=3O3S=4!#Ab&=5!#AbI=6!#Ab&P!wF+f1!sz&7O2S=8!#Aa5=9!$T4/eO3S=:!xG/S=;!v1c!$T:J!v'2!wV$<O3S==!{<0S=>!$THR!{?'3c!#CU&=?!{B8!$TP+!v$$@!{I2!{A6`O2S=A!w,&BO2S=C!{G&=A!t>/D!{J,;k!{J7l!{J?lO3S=E!{J,E!{J6m!{J%qQ<d!{J$!tz-1|Q;nO2S=FO2S=GQ<i!#tk%pQ!#V?$2S=HQ!&Iy%2klS=I!tW,1GQ=FO1S=J!$xo$5KO3S=KO!|9&Q!$&eolQ5uO7S=L!yJ,!$-1U!#KE1!yg%!ux%MO3S=N!ya+OQ5xO!$u}J5pQ5yO2S=P!v|05r!t&&QO2S=RQ5|!#680!%ej%!&;w%2S=S!ym/Q2qQ=HQ=K!#g6f=M!uo$k!#g6B=H!#g-&!s+$Vg02llS=T!xd,=FQ3t!#P<l=O!#4uJU!#OY+=R!#4`6V!#OC2=W!tvc!&BiO=N!#4P&0O2S=XO3S=Y!#<fUS=Z!ua'!&B`&=Q!s{&[!#<m9S=\!$I&1S=]!yO%g02nAS=^g02nlS=_!#f/'3t!#<b%!&_z&!t0$`g02oFS=a!#e=%=_Q8F!$D<$okS=b!se+!s]'!&AJ%!%Z''=cQ3tQ3!&Ac&!s|%dO<!{#a!%[%$=X!{#D`!{#'O4!{%%S=eQ1=!}O&=Fg030MS=fQ1<f!ti$gO2S=hQ4rQ=g!w2$FQ8GO2S=iO2O2p!'@O$g0317S=j!sm+Q!sh%!ug$kO2S=l!sh$kQ=iO2S=mO2S=nQ1oQ!s?+!t%%!v,%oO2O2S=pg031^S=qQ=lQ=m!sR4Vf0!y%$3Q30O1S=rO2S=sO2g032GS=tQ=lO1Q=a!w-$VQ4r!sY/!s4$!x0$tQ4rf1f0O2O1i2W1y!sH$W!sN%S=u!u,$k!wv&!uD%vQ=iQ=sg032eS=wQ3V!s%31J!tn0!s18!sJ$!th$GQ3Vg033K!s7%g033nQ1J!td&4O2i2X1m!s]$Xi2Y1n!s1$YS=x!w2$F!tk'FO2Q8GQ=rg034RS=y!#l{&!s%$8FQ8F!tZ::s!sj&8F!'C+$!uu'z!zm&=dO<S={OBS=|O<O6f0O4Q=pQ4yQ4{Q50Q51Q!&dW$4sO2S=}Q!&dL'4s!#q$$2NQ4t!#Mv0S=~!&cg%!&d7$4s!&d7+!tP$BS>!&d10!sh0!sF$1!uU&!|O4B!$Buv=NQ!%gB-!#RgAfQ8`Q=Y!$@M5!#=5Vo!tIT!&ME'O7S>2!#T/HS>3!{''o!#6_%66!#=A$>4f1!x:$f1Q1JQ>4!}g%>!%_~-5rf2!sJ%2Q5{!~$$>6!#SB4S>7f0!#3,%7O2S>8p,2spf5O3S>!%BZ%i2Z7!&iO$!%59$Zi2[!s7&!#M\$[i2\!s7&!#4}$\i2]!s7&5!s7$]i2^3Hx!#5K$^O2i2_2Hx!u_$_!{I%O8!$BU2Q!#cK$!uh%:O2Q<!'vH%!#Cs&Q!#Cn1>:O1g0357S>;Q1{Q1n!sc$O1!#C}%!#Nh%!#E|0;oO4!#FM4p!#FM>pO3S><!#FM'><!#FM5q!#FM$uQ<c!#FM6rO2S>=O2S>>!#7P%!#PW$!#FU&!#Br%>?!u`:=O1S>@!#FP,>A!#FP`!#F1w!u\$BO3S>C!#F1&>D!~6G!%kH/!#F[D!#FP5!tI$EO2S>F!w#$Q!%h`212HQ!#FI4>?Q>A!#FIf>BQ5BQ=M!#>HB>?!#FI0Q!#FD->=!#FDo>D!#CaI>G!#FD+>F!#CN5>H!#FD2>I!#FD~!#FD3>CQ=XO3S>J!#F9V>K!#F92>E!#6A%L!#F9:>M!#F92>NQ!#C;->=Q=gO2S>O!#C++>=!#C+$>P!#C+,Q!#C#'>=!#@W$>Q!#B0%>PO2S>RO2S>SQ1oQ!s?+!sr%!tq%T!#7s$UQ=qQ>QQ>R!sM3=!{c$VO2Q=tQ>Q!#B[?!#B6'=vQ>PQ>VQ!#A~^=xQ>=Q>=!#@S%>=!#A?&Q={OBS>W!#@A'>U!#@A/=}Q=~Q>0Q!#?,~!#?,5>C!#=bS>J!#?,4!#=jLXQ!#=j5!wv$Y!#=j0Y!x\&!$N%$!#=Q8[Q>!%Xm-Z!s+$[!s+$\!s+$]!s+$^!#Du%!#<XC!tV$\!#N-$>:!#:1,!#9~;\O1Q!#<[$;n!sf$!#<[As!#<[6t!#<[>tO3S>]!#<[+]!#<[5u!#<[$yQ<b!#<[6vO2S>^O2S>_!}+&!#<[0v!up&`!u[:^O1S>a!#<[-b!#<[~!#<[Y!u\$cO3S>d!#<['e!{dG!#<[d!tI$fO2S>g!w#$E!#<[I`Q>b!#<[gcQ5BQ>B!#<[C`!#<[>^!#<[pe!#:'Jh!#<[,g!#9p6i!#<[3j!#<[~!#<[4d!#<[%k!#<[Wl!#<[3f!#52%m!#<[;n!#<[3o!#<[0^!#<[%p!#<[,^!#<[%q!#<[8^!#<[%r!#<[&qO2S>sO2S>tQ1oQ!s?+!sr%!tq%u!#<[$vQ=qQ>rQ>s!sM3!#<[$w!#<[%r!#<[LqQ>w!#<[c^Q>^!#<[&^!#<[1x!#<[+v!#<[~!#<[Ld!#<[Tk!#<[^yQ!#<[5vO2S>z!#<[0z!x\&{!#<[=|!#<[q!tV$!&S5$Q>\!#<[-!#9~:}!#<[+!#6s$!#<[Aw!#<[6x!#<[>xO3S>~!#<[+~!#<[5y!#<[$~Q<a!#<[6{O2S?0O2S?1!}+&!#<[0{!up%?2!u[9?0O1S?3!#<[,?4!#<[~!#<[Y!u\$5O3S?6!#<[&?7!{dG!#<[d!tI$8O2S?9!w#$f!#<[H?2Q?4!#<[f?5Q5BQ>c!#<[B?2!#<[=?0!#<[o?!#:'J?:!#<[+?9!#9p5?;!#<[2?<!#<[~!#<[3?6!#<[$?=!#<[V?>!#<[2?8!#52$??!#<[:?@!#<[2?A!#<[/?0!#<[$?B!#<[+?0!#<[$?C!#<[7?0!#<[$?D!#;s%?CO2S?EO2S?FQ1oQ!s?+!sr%!tq%!&Xq$?HQ=qQ?DQ?E!sM3=rO2S?I!#<[$?D!#<[K?CQ?I!#<[b?0Q?!#s6&?0!#<[0?J!#<['?H!#<[~!#<[K?6!#<[S?=!#<[]?!#pC%!#<[0{O2S?L!#<[/?!+L~$S?M!#<[<?N!#<[q!tV$O!#<[%}!#:1,!#9~;O!#<[+v!sf$!#<[A|!#<[6}!#<[>}O3S?P!#<['?P!#<[5~eQ2qQ<3Q<`!#<[5<!vf$QO2S?R!}+&!#<[/!$[6$2S?S!u[:QO1S?T!#<[-U!#<[~!#<[X!u\%VO3S?!&XJ'?X!{dG!#<[c!tI%YO2S?Z!w#$8!#<[ISQ?U!#<[gVQ5BQ?5!#<[CS!#<[>Q!#<[pX!#:'J[!#<[,Z!#9p6\!#<[3]!#<[~!#<[4W!#<[%^!#<[W_!#<[3!#`D%?`!#<[;a!#<[3b!#<[0Q!#<[%c!#<[,Q!#<[%d!#<[8Q!#<[%e!#<[&dO2S?fO2S?gQ1oQ!s?+!sr%!tq%h!#<[$iQ=qQ?eQ?f!sM3!#<[$j!#<[%e!#<[LdQ?j!#<[cQQ?Q!#<[&Q!#<[1k!#<[+i!#<[~!#<[LW!#<[T^!#<[^lQ!#<[4!#4[$m!#<[0m!x\&n!#<[=o!#<[p!tV%p!#<[$?O!#<[-!#9~:p!#<[+{!sf$!#<[@<1!#<[5<2!#<[=<2O3S?q!#<[+q!#<[4<3!#<[$6Q<_!#<[55iO2S?!{z$s!}+&!#<[/!$p2$2S?t!u[:rO1S?u!#<[-v!#<[~!#<[R7]O3S?!$-#&S?x!{YG!#<Pc!vt%yO2S?z!vt$Y!#<PItQ?v!#<Pf7]Q5BQ?V!#<PCt!#<P>r!#<Pp!']mIS?{!#<P,z!#9e6|!#<P3}!#<P~!#<P4w!#<P%!$Z:VS@0!#<P3y!#5#$@1!#<P:@2!#<P2@3!#<P0r!#<P$@4!#<P,r!#<P$@5!#<P8r!#<P$@6!#;h%@5O2S@7O2S@8Q1oQ!s?+!sr%!tq%!&GM$@:Q=qQ@6Q@7!sM3=rO2S@;!#<P$@6!#<PK@5Q@;!#<PcrQ?r!#<P&r!#<P0@<!#<P'@:!#<P~!#<PLw!#<PT~!#<P]@=Q!#<P45iO2S@>!#<P/@>!x\&?!#<P<@@!#<Pp!tV%A!#<P%p!#<P-!#9s9@A!#<P'<0!sf$!#<PA4!#<P65!#<P>5O3S@B!#<P'@B!#<P56!#<P$:Q<^!#R,6!|^$CO2S@D!}+&!#R,07!up&E!u[:CO1S@F!#<P,@G!#R,~!#R,Y!u\$HO3S@I!#<[&@J!{dG!#R,d!tI$KO2S@L!w#$y!#<[H@EQ@G!#<[f@H!}|$]!#<[B@E!#<[=@C!#<[o@J!#:'JM!#<[+@L!#9p6N!#<[2@O!#<[~!#<[3@I!#<[$@P!#<[WQ!#<[2@K!#52%R!#<[;S!#<[3T!#<[/@C!#<[%U!#<[+@C!#<[%V!#<[7@C!#<[%W!#<[&VO2S@XO2S@YQ1oQ!s?+!sr%!tq%Z!#<[$[Q=qQ@WQ@X!sM3!#<[$\!#<[%W!#<[LVQ@\!#<[b@CQ@C!#<[%@C!#<[1]!#<[+[!#<[~!#<[K@I!#<[S@P!#<[^^Q!#R,57O2S@_!#<[0_!x\&`!#<[=a!#R,q!tV$b!#<[$@A!#:1,!#9~;b!#<['5i!sf$!#<[A8!#<[69!#<[>9O3S@c!#<[+c!#<[5:!#<[$>Q<]!#<[6;O2S@dO2S@e!}+&!#<[0;!up&f!u[:dO1S@g!#<[-h!#<[~!#<[Y!u\$iO3S@!%<-'@k!{dG!#<[d!tI$lO2S@m!w#$K!#<[IfQ@h!#<[giQ5BQ@H!#<[Cf!#<[>d!#<[p!%@JJ@n!#<[,m!#9p6!%@43@p!#<[~!#<[4j!#<[%q!#<[Wr!#<[3l!#52%s!#<[;t!#<[3u!#<[0d!#<[%v!#<[,d!#<[%w!#<[8d!#<[%x!#<[&wO2S@yO2S@zQ1oQ!s?+!sr%!tq%!$aF$@|Q=qQ@xQ@y!sM3!#<[$}!#<[%x!#<[LwQ@}!#<[cdQ@d!#<[&d!#<[1~!#<[+|!#<[~!#<[Lj!#<[Tq!#<[]A0Q!#<[5;O2SA1!#<[/A!$v'%A2!#<[<A3!#<[q!tV$4!#<[%b!#<[-!#9~9A4!#R8+7!sf$!#<[A<!#<[6=!#<[>=O3SA5!#<['A5!#<[5>!#<[$BQ<\!#<[6?O2SA6O2SA7!}+&!#<[0?!up&8!u[:6O1SA9!#<[,A:!#<[~!#<[Y!u\$;O3SA<!#<[&A=!{dG!#<[d!tI$>O2SA?!w#$l!#<[HA8QA:!#<[fA;Q5BQ@i!#<[BA8!#<[=A6!#<[oA=!#:'IA@!#<[+A!%8%5SAA!#<[2AB!#<[~!#<[3A<!#<[$AC!#<[VAD!#<[2A!#`D%AE!#<[:AF!#<[2AG!#<[/A6!#<[$AH!#<[+A6!#<[$AI!#<[7A6!#<[$AJ!#;s%AIO2SAKO2SALQ1oQ!s?+!sr%!tq%MO2O2SANQ=qQAJQAK!sM3=rO2SAO!#<[$AJ!#<[KAIQAO!#<[bA6QA6!#<[%A6!#<[0AP!#<['AN!#<[~!#<[KA<!#<[SAC!#<[^QQ!#<[5?O2SAR!#<[0R!x\&S!#<[=T!#<[q!tV$U!#<[$A4!#:1,!#9~;U!#<[+;!sf$!#<[A@!#<[6A!#<[>AO3SAV!#<[+V!#<[5B!#<[$EQ<[!#}?6bO2SAWO2SAX!}+&!#}?0b!up&Y!u[:WO1SAZ!#<[-[!#<[~!#<[X!u\%\O3SA!#5d&SA^!{dG!#}Jd!tI$_O2SA`!w#$>!#<[IYQA[!#<[g\Q5BQA;!#<[CY!#<[>W!#<[p^!#:'Ja!#<[,`!#9p6b!#<[3c!#<[~!#<[4]!#<[%d!#<[We!#<[3!#`D%Af!#<[;g!#<[3h!#<[0W!#<[%i!#<[,W!#<[%j!#<[8W!#<[%k!#<[&jO2SAlO2SAmQ1oQ!s?+!sr%!tq%n!#<[$oQ=qQAkQAl!sM3!#<[$p!#<[%k!#<[LjQAp!#<[cWQAW!#<[&W!#<[1q!#<[+o!#<[~!#<[L]!#<[Td!#<[^!%CR&!#<[-!#4[$s!#<[0s!x\&t!#<[=u!#}Jq!tV$v!#<[%U!#<[-!#9~:v!#<[+?!sf$!#<[AC!#<[6D!#<[>DO3SAw!#<[+w!#<[5E!#<[$IQ<Z!#R86FO2SAxO2SAy!}+&!#R80F!up&z!u[:xO1SA{!#<[-|!#R8~!#R8Y!u\$}O3SA!$,'&SB0!{dG!#R8dFO2SB1O2SB!yQ%_!#<[IzQA|!#<[g}Q5BQA\!#<[Cz!#<[>x!#<[oB0!#:'IB3!#<[+B!#9p6B4!#<[2B5!#<[~!#<[4~!#<[$B6!#<[VB7!#<[2B!#`D%B8!#<[:B9!#<[2B:!#<[0x!#<[$B;!#<[,x!#<[$B<!#<[8x!#<[$B=!#;s%B<O2SB>O2SB?Q1oQ!s?+!sr%!tq%@O2O2SBAQ=qQB=QB>!sM3=rO2SBB!#<[$B=!#<[KB<QBB!#<[c!s%$!#<[%x!#<[0BC!#<['BA!#<[~!#<[L~!#<[SB6!#<[]BDQ!#R85FO2SBE!#<[/B!%@i%BF!#<[<BG!#R8q!tV$H!#<[%v!#<[-!#9~9BH!#}J+b!sf$!#<[AG!#<[6H!#<[>HO3SBI!#<['BI!#<[5I!#<[$MQ<Y!#<[6JO2SB!s'$K!}+&!#<[0J!up&L!u[:JO1SBM!#<[,BN!#<[~!#<[Y!uW$OO3SB!$,'&SBQ!{dG!#<[d!tI$RO2SBSQ1pQB1!#<[HBLQBN!#<[fBOQ5BQA}!#<[BBL!#<[=BJ!#<[pQ!#:'JT!#<[,S!#9p6U!#<[3V!#<[~!#<[3BP!#<[%W!#<[WX!#<[3!#`D%BY!#<[;Z!#<[3[!#<[/BJ!#<[%\!#<[+BJ!#<[%]!#<[7BJ!#<[%^!#<[&]O2SB_O2SB`Q1oQ!s?+!sr%!tq%a!#<[$bQ=qQB^QB_!sM3!#<[$c!#<[%^!#<[L]QBc!#<[bB!tQ$!#<[$BJ!#<[1d!#<[+b!#<[~!#<[KBP!#<[TW!#<[^eQ!#<[5JO2SBf!#<[0!%@i%Bg!#<[=h!#<[q!tV$i!#<[$BH!#:1,!#9~;i!#R8+F!sf$!#<[AK!#<[6L!#<[>LO3SBj!#<[+j!#<[5M!#<[$PQ<X!#<[%!&Nn$BJ!#<E0!&Qn$2SBk!uE97>O1SBl!#<E-m!#<E~Q5<Q<k!z`G!#;WW<n!u{$R!#;AIkQBm!$dwgoQ5BQBO!#;ACk!#;A=7>Q3tQ<!$7p~!$7p4<!$7p%Bn!#9LWo!#9L2<!$q'%Bp!#9L;q!#9L3r!#9L/7>!#9L%s!#9L+7>!#9L%t!#9L77>!#9L%u!#9L&tO2SBvO2SBw!~+$u!#8}+7!#|-%Bx!#9L$yQ=qQBuQBv!sM3!#9L$z!#9L%u!#9LLtQBz!#9Lb7>Q7>!#9L%7>!#9L1{!#9L+y!#9L~!#9LK<!$7pTBn!#9L^|Q!#9L42~O2SB}!#9L0}!x\&~!#9L<C0!#9Ld!&[B$Bi!#99-!#6r9<r!#99+J!+>Z$!#99@N!#996O!#99>OO3SC1!#99'C1!#995P!#99$SQ<W!#99%!&FP%n!#990!&cH$2SC!%8=93kO1SC3!+0P$5KO3SC!%K=a!+c#-!zJ9=5!#53F!&D@+!u6$5O3SC!%53V!&O2$5_O2SC7!vG$8!z3%f1!t%&!%526f0!&D@+2SC!+B'02qQC2QC!%Jtg=3Q5BQC!%5?CC!%Jt>!-hb$!&I%~!&I%5=4Q8VO3SC:!#9tVC;!#9t&!&Hv%Q=7Q36O!&Q8:SC<Q!&Hg0!wD&=^Q!&;<-]O!&;<06O2SC=Q!&;73Q!&;25=cQ3]Q3!$2t&!sb%>!&:zh8!$}?CC=f!&:z2C?!#<H+3k!#<H$C@!#<H+3kQ99O2SCA!#<H&D!#<H-3k!#<H$C!%L-$kQCAO2SCCO2SCDQ1oQ!s?+!sr%!ug%EO2O2SCFQ=qQCBQCC!sM4!#;?,6O1SCGO2SCH!#<X$CB!#<XKCAQCH!#<Xb3kQ3!&:{&3kO2Q99QCGQ!&91M=z!xd&C>O<SCIOBSC!%LD+CF!#=9~!#=9K=4!#=9SC:!#=94!#^jWD!tI0SCK!tLG5!#Q,+SCL!#>WIC!,,r'!#>W%f0!&Si$CN!#>V/CN!zj$!#;-+f1!&7[,!#Vo$CO!#>k6Pf0Q>8p,1Sf5O3SCQ!#3X,!#>xV!&UM/mO2SCR!#<o,!#<d:=B!#?''3m!uX$!#?'AQ!#?'6R!#?'>RO3SCS!#?'+S!#?'5S!#?'$VQ!'[p$!#Se'3nO2Q=!#?',m!&Z5$CT!#?'9nO1SCU!#?'-V!#?'~!zqEAQ5BQC!%c%'CWQ=>!#>mH!#>b$!u~%C8O2SCXQ=?!#QD1!#>N5TQCV!#>NfC5Q5BQ=<!#8|CT!#>N>nQ3!%Joc!&cY+CW!#=kJY!#=k&PQCX!#=[6ZQ!&bF0!#@@~!#@@3C6!#@@%[!#@@W\!#@@2C8!#@@@]!#@@2!#=f/n!#=f%^!#=f,n!#=f%_!#=f8n!#=f%`!#=f&_O2SCaO2SCbQ1oQ!s?+!sr%!#=f$c!#5e$dQ=qQC`QCa!sM3!#=V$e!#=V%`!#=VL_QCe!#=VcnQ3n!#=V&n!#=V'!#<u$f!#<u+d!#<u~!#<uKC!%b;TC[!#<u4!#;WLgQ!#;W4mO2SCh!#;W0h!#;W+!#;?8iQ!#;2c!#5k%RO2Q=D!#;#%!#8`9CR!#;#+c!u$$!#;#AT!#;#6U!#;#>UO3SC!#e?+C!#e?6Ve!'i0Kg035W!t902VQ9N!t<%O2SCkQ;eQ2VQCkQ;g!s/'i!s/'l!s/'p!s/'t!s/'x!s/'}!s/&<2!s/'5!s/'9!s/'=!s/'A!s/'D!s/'H!s/'L!s/'O!s/'R!s/'UQ2lQCk!,@mJSClO4SCmeQCmg036fp,2fxQ1Pg0388SCnQ!,qM>sO1SCoO1!s$1SC!uy$2TQ2nQ2lQ2TO1O3SCq!s<$;Q9OO1Q8<Q9OQ6z!+~&$!s<2|!s<771!s<83!+~G$!s<&!+Eu,CrQ9RQ;;QClp+02KQ6<Q6=!'L'$Q2D!-Gf-g039VQ75Q2GO1SCsQ2V!tV$G!#P+$!s4,!,mu%1SCt!s<'v!sE-\!sS0]!s4,F!s%$zg03:eQ73Q1!&{W$75Q1NO1SCu!uQ%!s_&r!sm0s!s40tO1SC!tB+`!s/&73!s8'!tf'7!s['75Q1BQ9VO1SCwO!s<-2N!tn0`Q75Q3Z!-&K$!s<2c!s<2zQ!u$/z!sz-!/z%%!t#5j!t#71!0%V4u!y`1x!s]/GQ6UO1SCy!s7-!uN$z!s7-WO1SC{!s7-XO1SC|!s7-YO1SC}!s7-ZO1SC~!s7-[!w9/6!xD06]!s40^!-#'$!z9$3!s$aSD0Q2Vg03<3SD1g03=?SD2!'D:&]!vd$_O1!'RG$D1Q!sB&j!sB&2N!sB2vQ2~Q3tQC~!s=2<J!s=$}!s=3F!s=$|!s=25b!s=${!sT3?!s=$z!s=3;!s=$y!s=37Q!,zV%T!tt45i!sB'S!sB4<0!sB'R!sB4;{!sB'Q!sB5v!sB'H!sB5r!tq$v!s=3n!s=$tO4Q2lQD1!x?CSD3QCoQ!'Vs$!'pS'!'pB'!'p1'!'ox'!'og'!'oV'!'oE'!'o4'!'n{'!'nj'!'nY'!'nH'!'n7'!'m~'!'mm'!'m\'!'mK'!'m:'!'m%';9!s/&!'ZV/n!'Y65!'ZV&!sB7S!s=9\!s=9]!s=9q!s=9r!s=9s!s=9t!s=86H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9!x$96!wd96T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9!yl96!yl96^!s=%!'u5L!s$cQ2VQ;dQ6w!s/'u!s/'~!s/&;k!s/'o!s/'s!s/'!s\';|!s/&<1!s/'4!s/'8!s/'<!s/'@!s/'C!s/'G!s/'K!s/'N!s/'Q!s/'TQ2lQ;d!#51D4O!uR-!#G&$;dO2SD5Q!'WN$!uT%6w!wF%!s=0u!s=&lQD5!t8%QD4!sn&!s%&OQ3VO2SD6Q:sO2SD7Q9OO2SD8Q9QQ!s4$!s/$6Q:sQ9Q!sV%!-4K$O4!#\R$73!tH&!sYDNO4!$/E$71!sYHtQ2a!sY'6|!sYK!t4+6z!ur&8!w+-9SD9Q9CQ4GQ9Ng03>KSD:Q54!+yv$2SD;!s}$!s9+Q!sU$O4SD<O2Q1?QD;g03?ZQ1PQCnQCpQ5KQCqQCrg03@aQ2D!#Fi$g03B3SD=!td$<O2QClO5Q!+{-&8QD<O3dQ5Lg03BSSD>Q1!/Al%6f1O!-{3$?Q16f2O1f!'st$!,&+$=ff3f2O2!s/%1O2O3SD!%&L%!sI,!+<G$!s/$0O2!sc%16f3O1!sA$!-h/%SD@QD?!sB&4O1!t$$!sB&g03C!sS$f0O3f0n20!#O6&12!s-%0i2`2b!#QX$`i2a2b!-[X$!-ae$YSDAQ!uM4D!'~D$`!s+$a!s+$YSDBf0Q1<Q2EQ1GQ2DO1SD!%Q]&2D!w<%!uM$!sK%!uO$Q1<QDCO2O3dO4i2b1HpB212bf4f3!u+&!/tc,1og03CUSDD!'pJ%L!'tz-DEg03D`QD9O1SDF!w3%oQ2!%xv&!0B#$3Ejg03G8Q9Rg03HFO2QD!$QC$2nO3SDGQ!,#'&!wD%SDH!,#7%Nf!-lC3!t`%IOSD!#TY,DEQD9O4!-mw4L!-mw2!/mE%0Q!+~L$!u7$JY!u7&JO2O1g03KaSDKQD!s`&g03Ln!sH&LO3!so$!#UV$!#Vc%!u@$!vO,Q!vJ+M!vJ0MQ!v@0!um+!ud+O!ud8Q!u_0M!u_:M!u_CMQ!uU%QDKQDM!su'!uF9!-qtIO!tB1SDN!-qw?O!#Yb$!-qw:Q!xi%OO!-qzL!w52O!w50P!w5=!t33!w+4P!w+/DN!vl5P!vl/P!vl;!tl0P!tl0QQDFf1!tl5!v,+R!x{FQ!x{:P!x{:1!u5'Q!u5/Q!u59!xsJS!xs3R!xs@S!xsAU!xs%S!xsN!w#+R!'}l-DFf3!v|51@f6f1O2Q!t03!vy3!sx%S!wy0T!y'0R!vt+4!vt'T!vt/T!vt:!t`57!t`$!uv%V!xdE!ti%T!ti0U!xw:T!xw:5!u%'U!u%/U!u%7!xuJ!0:C1SDV!xu@W!xuA!0:LS!vp19!vp-X!vpKW!vp0W!x[0V!vX+8!vX'W!vX/W!vX8!t58X!t50X!x#:X!x#:9!tM'X!tM/X!tM5!w}J!0=K1SDY!w}@[!w}A!0=TR!v<5Z!}z0!wH-Y!uy+<Q!,=n-[!vm0Z!v4/Z!v47!uw3\!uw3[!t7+=Q1G!#dz$D\g03N7SD]Q!s%L!s{&=Jg03O?SD^Q3t!#B\%!vK%\!0Wr,3O!0Wm%D!/AB&3Q>@Q!s[=30!sV&`!sV,a!sV82Y!sH+?3!sH9e!sH,T!sH9g!sH,u!sH9j!sH+@F!sH9k!sH,gQ!v,@4:!v,+a!s[+A9!s[A3!0[Q'Db!s[,Z!s[>4`!sV&c!sV,{!t3A11Q1RO!t8,d!s`+BM!uJB7!s[+!w5,Bl!t=D2\!t=-f!s`+C!x9%]!,=u$DgO3QCU!s9&3_O2SDh!{[+SDi!#zK'!|\&!{K2!|\+\!|\0jQCs!|\+j!|\'3!|\>]!#4e9>QD\Q!|LX!v?6]Q!|4C]Q!{~C]!{~D]!{~D]!{~D]!{~D]!{~D]Q!{kC]Q!{XC]Q!{JC]Q!{2C]Q!zwC]Q!z_2!zT'!zI,!#8h$ef0O1QDiQDAQ!#Qx'HQD\!#Qp&G!#Qp2H!#Qp+\O!#Qp$!#Qk$!#>2&A!sM$GQ!0{b%<!sj$dO3QD\O3!-uv%D\Q1=!zr5_!zr:@f0!zql_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqD_!zqG012Lf1Q2Hf0O6!yV5^!yV:?!{:$!yWj^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWD^!yWF+02EQ1ig03P<SDkQ!/]TIHL!+Y?$p!0''zQ=!wd7`!z$+f0OJQ=G!$IO&FQ8FQD=Q2<!s\6a!s\&SDlO2SDmO2SDnO1!$>S%!,DK%23Q=FO2SDo!szHb!tX+SDpO2O1O2!,EZ$!sw,5!sw&q!swHc!sw-!'EA$2!1';/!0f6&!slAd!sl-s!sl$!/brK!~CBe!~C-SDtQ1hO;!#Mb'!s+8f0Q=WQ=GeQ4WQ:sQ3tQ:s!v&/!'g'$SDu!$B{%!#h,$vQ=]Q1pQ=!$fh$SDweSDxQDng03QOSDyQ3tQ!x8%zO6!t&021Q!x,%Du!wS'!s|%!$LU+!$?lW!-hH\!-,5O!-'N,SD{!$?o'!tL]!$Gx$8zQ=MO3SD|!tZH!s[%D|Q=X!-OR$!-,5/!$AHF!w-'!,Nh$^!-+Q$1p!'n$%2SD}!sB'aQ1JQ7!'d5%D~O!+3G&D~Q3!,+u%!$I+5M!'}L'1Sp+02NO!+770!xu+=i!xu'SE0eQE0eQDnQ!yM8!}[$Du!}%0!yR6!yU6!+C,D!-5BWlQ5!-vs/jO7SE1!y'`!sz%!xN%7T!y'%E2!y'NE2!y']!s+$!-me,!-1^%C!-lf$1p!#u%%2SE!-31&1J!$[x$SE4Q!-jo$3!+/6$E5!yG%E6!yG+E6!yG@!s+$N!+'s+PBL!0lk++02M!#I%%!yX/q!#43%!y$/!yV9!#7@-f0O!'sc$12Yg03ReSE7!0vn$|Q1n!'zx$p+02T!$YpH!wZ@oQ5BQ!+/W'!$ptEpQ66Q>4!v@$!/?<:!tfe!+&P%!/A;MpQ>5Q67!tf@O8!w-/GO3!wR+O5!#;%XmO3Q1hO;Q!#A,X!ss1pO3!#A8r>=!#?^8!#Gp%f0OJQ!'pp$!'ec%!#?C?!s\$SE8O2SE9O2SE:!#A85>=O2SE;!szHd!tX+SE<!#A8:!sw%=!swHe!sw->!#A8=!slAf!sl-?!#A8S!#A;Ag!#LXCg!#LX,SE@!#A]H>IQ>>!#A]6!ua$!#A]%EA!#A]-EBQ>N!|H$P!#A]$ECeSEDQE:Q!#AX$!xX%E!#;14!xM%EA!#AXo!#@=p>BO3SEF!#:8NF!#@=c!#?|5rO2SEG!#9[+G!#?|NP!#?|4!wA%>P!#?|+HeQ!s&$:Q!wq8!|G$EA!#?|w!#?3p!wy%I!wyOI!#?3l!#>r'!#>i$E5!x&&J!x&,J!#>__O!#>_4!wc%>P!#>_1!x97!#4g-!#>_-Q!#>Z/>=!#>Z%V!#>Zj!+$$'!#>ZKY!#>Z~3VQ!'zq%!#>ZPZ!#>ZL!'z2$3!wM+!#>ZO!#8K0r!#81$E9!#>ec!s~1s!s~&<!#>pu^!#=>7!#_@&!#>p$_!#9R&^!#<{@!s\%SEKO2SELO2SEM!#>p6^O2SEN!szHf!tX+SEO!#>p;!sw$P!swHg!sw-Q!#>p>!sl@h!sl-R!#>pV!#>sAi!#>sCi!#dMCi!#dM,SES!#?=IjQ>_!#?=7^!#?=,T!#?=/UQ>o!}'$q!#?=%VeSEWQEM!#?=&!x}$X!#:J5!xr$ET!#?=~!#?=bcO3SEY!#:BNY!#?=vvO2SEZ!#:9+Z!#?=NR!#?=5!#D7$q!#?=+[eQ!s&$MQ!wq8!|l$ET!#?=~!#?=j!wy$\!wyO\!#?=~!x&%]!x&,]!#?=_Q!#?=5P!}5&!#?=1!x96!#54-!#?==^!#?=%X!#?=kd!#?=Rz!#?=~3VQ!'}S%!#?=P{!#?=M^!#?=&!wM%!#?=RQDtQ>@QE>!#8-$EL!#?:f!#9mAf!#9m1E?!tK&O!#?_t?0!#>,8!#tO%f0OJQ!'v1$!'j|%!#=j?!s\$SE^O2SE_O2SE`!#?_5?0O2SEa!szHh!tX+SEb!#?_:!sw%c!swHi!sw-d!#?_=!slAj!sl-e!#?_Y!xsBk!#?bCk!#?bCk!#}1Ck!#}1,SEf!#@+H?<Q?1!#@+6!vS$!#@+&g!#@+/hQ?AQ1pQ?!&~N$SEieSEjQE`!#@+&!yJ$k!#;95!y?$Eg!#@+~!#@+a?5O3SEl!#;1Nl!#@+v{O2SEm!#;$+m!#@+NT!#@+5!wA$?C!#@++neQ!s&$`Q!wq8!}9$Eg!#@+~!#@+i!wy%o!wyOo!#@+~!x&%p!x&,p!#@+_S!#@+5c!}5&!#@+1!x96!#5Y-!#@+<?0!#@+%Z!#@+j!+-3'!#@+J?L!#@+~3VQ!+$|%!#@+O?M!#@+L!+$=$3!wM+!#@+SE@Q>aQEQ!#8-$E_!#@+i!#::Ah!#::Ch!#::1ER!tp&b!#@QuQ!#>w8!$8`%!#@Q$R!#:A&Q!#>\A!0Wf$EqO2SErO2SEs!#@Q6QO2SEt!szHj!tX+SEu!#@Q;!sw$v!swHk!sw-w!#@Q>!sl@l!sl-x!#@Q\!y@Bm!y@Dm!#@TCm!#@TCm!$>_Cm!$>_,SEy!#@vI]Q?R!#@v7Q!#@v,z!#@v/{Q?b!~d$!,9r%E|eSE}QEs!#@v&!yo$~!#<'5!yd$Ez!#@v~!#@vbVO3SF0!#;{MF0!#@vu<0O2SF1!#;r'F1!#@vNV!#@v5!wA$?d!#@v'F2eQF2eQEsQ!wq8!}^$Ez!#@v~!#@vj!wy$3!wyO3!#@v~!x&%4!x&,4!#@v_U!#@v5v!}5&!#@v1!x96!#5~-!#@v=Q!#@v%\!#@vkW!#@vRm!#@v~3VQ!+,?%!#@vPn!#@vMQ!#@v&!wM%!#@vTSQ?3QEd!#8-$Er!#@vl!#:_Aj!#:_Cj!#:_Cj!#:_1Ee!u=&u!#ACur!tO9!$R[%!#AC$!#:f'r!#?NA!s\$SF5O2SF6O2SF7!#AC6rO2SF8!szHl!tX+SF9!#AC;!sw$:!swHm!sw-;!#AC>!sl@n!sl-<!#AC_!yeBo!yeDo!yeDo!#AFCo!#AFCo!$Y#Co!$Y#,SF=!#AhI}Q?s!#Ah7r!#Ah+F>!#Ah-F?Q@3Q1pQ@5!#Ah$F@eSFAQF7!#Ah%!z<%B!#<u4!z1%F>!#Ah~!#Aha7]O3SFC!#<mNC!#Ahu5iO2SFD!#<d+D!#AhNX!#Ah4!wA%@!2@r+FEeQ!s&$7Q!wq8!~'$F>!#Ah~!#Ahi!wy%!$9xNFF!#Ah~!x&%!$:%+FG!#Ah_W!#Ah4!wc%@5!#Ah1!x97!#6K-!#Ah=r!#Ah%^!#Ahkw!#AhQ@>!#Ah~3VQ!+2W%!tfP@?!#AhMr!#Ah%!wM&!#AhTfQ?TQEw!#8-$F6!#Aho!#;+Al!#;+Cl!#;+Cl!#;+Cl!#;+1Ex!ub&9!#B5t@C!tO9!$mH%f0OJQ!++L$!'y?%!#@@?!-Fp$FHO2SFIO2SFJ!#B55@CO2SFK!szHn!tX+SFL!#B5:!sw%M!swHo!sw-N!#B5=!sl@30!sl-O!#B5b!z2A31!z2C31!z2C31!z2C31!#B8B31!#B8B31!$t9B31!$t9,SFP!#BZH@OQ@D!#BZ6!wj$!#BZ&Q!#BZ/RQ@TQ1pQ@V!#BZ%SeSFTQFJ!#BZ&!za$U!#=g5!zV$FQ!#BZ~!#BZa@HO3SFV!#=_NV!#]Dv7O2SFW!#=V+W!#BZNZ!#BZ5!wA$@V!#BZ+XeQ!s&$JQ!wq8!~P$FQ!#BZ~!#BZi!wy%!$==NFY!#]D~!x&%!$=F+FZ!#BZ_Y!#BZ5M!}5&!#BZ1!x96!#6p-!#BZ<@C!#BZ%`!#BZj!+=e'!#BZK_!#BZ~3VQ!+8V%!#BZP`!#BZL!+7o$3!wM+!#BZTyQ?uQF;!#8-$FI!#BZr!#B]An!#B]Cn!#B]Cn!#B]Cn!#VcCn!#;Q1F<!v/&L!#C#ud!u]9!%1#%!#C#$e!#;X&d!#A2@!s\%SF[O2SF\O2SF]!#C#6dO2SF^!szG30!tX+SF_!#C#;!sw$`!swH1!sw-a!#C#>!sl@2!sl-b!#C#e!#C&A3!#C&C3!#C&C3!#C&C3!#C&C3!#C&C3!#C&C3!%8=B33!%8=,SFc!#CLIpQ@e!#CL7d!#CL,d!#CL/eQ@uQ1pQ@w!#CL%feSFgQF]!#CL&!{-$h!#>Y5!z{$Fd!#CL~!#CLbiO3SFi!#>QNi!#CLv;O2SFj!#>H+j!#CLN\!#CL5!wA$@w!#CL+keQ!s&$]Q!wq8!~u$Fd!#CL~!#CLj!wy$!$@]NFl!#CL~!x&%!$@f+Fm!#CL_[!#CL5`!}5&!#CL1!x96!#7=-!#CL=d!#CL%b!#CLkj!#CLQA1!#CL~3VQ!+?G%!#CLOA2!#CLMd!#CL&!wM%!#CLSF=Q@FQFN!#8-$F\!#CLu!#;vA0!#;vC0!#;vC0!#;vC0!#;vC0!#;vC0!#;v1FO!vT&_!#CqtA6!v#9!%MP%f0OJQ!+:-$!+-y%!#A|?!s\$SFnO2SFoO2SFp!#Cq5A6O2SFq!szH2!tX+SFr!#Cq:!sw%s!swH3!sw-t!#Cq=!slA4!sl-u!#Cqh!z|B5!z|D5!z|D5!z|D5!z|D5!z|D5!#CtC5!#CtC5!%U3B35!%U3,SFv!#D>HABQA7!#D>6!x\$!#D>&w!#D>/xQAGQ1pQAI!#D>%yeSFzQFp!#D>&!{S${!#?K5!{H$Fw!#D>~!#D>aA;O3SF!%KVNF|!#D>v?O2SF}!#?:+}!#D>N^!#D>5!wA$AI!#D>+~eQ!s&$pQ!wq8!xv$Fw!#D>~!#D>i!wy$G!$C}NG0!#D>~!x&$G!$D-+G1!#D>_]!#D>5s!}5&!#D>1!x96!#7b-!#D><A6!#D>%d!#D>jA<!#D>RR!#D>~3VQ!+G&%!#D>PS!#D>L!+FC$3!wM+!#D>TPQ@gQFa!#8-$Fo!#D>x!#<CA2!#<CC2!#<CC2!#<CC2!#<CC2!#<CC2!#<CC2!#<C1Fb!vy&r!#DcuW!vI9!%jk%!#Dc$X!#<J&W!#BnA!&|c$G!s'$3O2SG4!#Dc6WO2SG5!szH4!tX+SG6!#Dc;!sw$7!swH5!sw-8!#Dc>!sl@6!sl-9!#Dck!{IB7!{ID7!{ID7!{ID7!{ID7!{ID7!{ID7!#DfC7!#DfC7!%rsB37!%rs,SG:!#E0IcQAX!#E07W!#E0+G;!#E0-G<QAhQ1pQAj!#E0$G=eSG>QG4!#E0%!{x%?!#@=4!{m%G;!#E0~!#E0b\O3SG@!#@5N@!$BJvbO2SGA!#@++A!#E0N`!#E04!wA%Aj!#E0'GBeQ!s&$4Q!wq87!wq%!#E0~!#E0j!wy$!$GENGC!$BJ~!x&%!$GN+GD!#E0__!#E04!wc%Aj!#E01!x97!#8/-!#E0=W!#E0%f!#E0k]!#E0Rs!#E0~3VQ!+OW%!#E0Pt!#E0MW!#E0%!wM&!#E0TcQA9QFt!#8-$G3!#E0{!#<hA4!#<hC4!#<hC4!#<hC4!#<hC4!#<hC4!#<hC4!#<hC4!#<h1Fu!wF&6!#EUux!tO9!&0x%!#EU$y!#<o&x!#C`A!s\$SGEO2SGFO2SGG!#EU6xO2SGH!szH6!tX+SGI!#EU;!sw$J!swH7!sw-K!#EU>!sl@8!sl-L!#EUn!{nB9!{nD9!{nD9!{nD9!{nD9!{nD9!{nD9!{nD9!#EXC9!#EXC9!&9MB39!&9M,SGM!#EzHB5QAy!#Ez7x!#Ez,N!#Ez/OQB:Q1pQB<!#Ez%PeSGQQGG!#Ez&!|E$R!#A/5!|:$GN!#Ez~!#Ezb}O3SGS!#A#NS!#d+vFO2SGT!#@v+T!#EzNb!#Ez5!wA$B<!#Ez+UeQ!s&$GQ!wq8J!wq%!#Ez~!#Ezj!wy$!$JeNGV!#d+~!x&%!$Jn+GW!#Ez_a!#Ez5J!}5&!#Ez1!x96!#8T-!#Ez=x!#Ez%h!#Ezk~!#EzQBE!#Ez~3VQ!+Xv%!#EzOBF!#EzMx!#Ez&!wM%!#EzTvQAZQG8!#8-$GF!#Ez~!#=5A6!#=5C6!#=5C6!#=5C6!#=5C6!#=5C6!#=5C6!#=5C6!#=5C6!#=51G9!wk&I!#FGtB!wW:!vI&f0OJQB!$bS&BJ!#DRA!s\$SGXO2SGYO2SGZ!#FG5BJO2SG[!szH8!tX+SG\!#FG:!sw%]!swH9!sw-^!#FG=!slA:!sl-_!#FGq!|;B;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!|;D;!#FJC;!#FJC;!&XqB3;!&Xq,SG`!#FlIVQBK!#Fl6!ys$!#Fl&a!#Fl/bQB!|$$B]!#Fl%ceSGdQGZ!#Fl&!|j$e!#Ay5!s]$Ga!#Fl~!#FlaBOO3SGf!#AqNf!#FlvJO2SG!/d<+Gg!#FlNd!#Fl5!wx&!#Fl+heQ!s&$ZQ!wq8]!wq%!#Fl~!#Fli!wy%!$N,NGi!#Fl~!x&%!$N6+Gj!#Fl_c!#Fl5]!}5&!#Fl1!x96!#8y-!#Fl<BJ!#Fl%j!#Flj!+h>'!#FlKf!#Fl~3VQ!+c/%!#FlPg!#FlL!+bH$3!wM+!#FlSG:QA{QGK!#8-$GY!#Fl~!#=ZD8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=ZC8!#=Z1GL!x8&\!#G9t7>!tO9!&oh%f0OJ!+_h%!+WT%!#ED?!12f$GkO2SGlO2SGm!#G957>O2SGn!szH:!tX+SGo!#G9:!sw%p!swH;!sw-q!#G9=!slA<!ua+rO2SGsO2SGt!#G?r!|fB=!|f+SGu!|i;=!|i+SGv!|l;=!|l+SGw!|o;=!|o+SGx!|r;=!%dF+Gy!|u;=!%JN+Gz!|x;=!%/d+G{!|{;=!$l0+G|!|~;=!$Ob+G}!}%;=!$2J,~!#G`:=!#l@+H0!#Gc:=!#MD+H1!&yY93=!zD,H2!#7E%!#H0C<pQ<h!#H06!zj$!#H0%H3!#H0-H4QBrQ1pQBt!#H0$H5eSH6QGm!#H0&kO2SH7!#C=5!}V$H3!#H0~!#H0X9!$GsN9!%drv2~O2SH8!#Bv'H8!#GzNf!#Gz5!+lL$t!#Gz'H9eQH9eQGmQ!wc8p!wc%!#Gz~!#Gz`!2^xI!#HI%p!#Gl~!wt%:!wt,:!#Gl_e!#Gl5p!|q&!#Gl1!x'6!#9T-!#Gl<7>!#Gl%l!#Glj<!$ixRB}!#Gl~3VQ!+qO%!#GlP~!#GlL!+ph$3!wM+!#GlTMQBMQG^!#7j$Gl!#7M%g03T:!#GnO3HFS!#GtO!#>7A:!#GwC:!#GwC:!#GwC:!#GwC:!#GwC:!#GwC:!#GwC:!#GwC:!#GwC:!#^SC:!#^S1G_!xe&oO3SH;!#HDr3kQ2Nf0!|Te=4Q65Q!052'!|TF!s]$CNQCNO3!|W,1S!|V2L!|<OH;!';-'!5@|,!vS42N!vLXO<!}+$UP!}+dG`!xB$q!'=-+SH<!tukQ3nQ3_!xCgC6Q65!+ZA+!xCLhQCh!xCn<!'@C'!xCB3_!x<UVfSH=!'blE3>!3fML3!2&;%!'bi93@f1O!'biIf]QH=!td>=!'IW9^Q2!5?_&!tu0Mf^Q2N!+D4'3!u+/!56w81@f`f1O!'i%%3!57$E!#9QIQ!#9WC<!#9W%SH>O2SH?O3SH@!#9`8<!#9`%SHAO2SHBO3SHC!#9i8<!#9i%SHDO2SHEO3SHF!#9r8<!#9r%SHGO2SHHO3SHI!#9{8<!#9{%SHJO2SHKO3SHL!#:+8<!#:+%SHMO2SHNO3SHO!#:58<!%\U&HPO2SHQO3SHR!#:>8<!%A#&HSO2SHTO3SHU!#:G8<!$|_&HVO2SHWO3SHX!#:P8<!$_M&HYO2SHZO3SH[!#:Y8<!$AI&H\O2SH]O3SH^!#QR8<!#zS&H_O2SH`O3SHaQBlQGsO3SHb!#5l+c!~Z'SHdQ2q!{g5<!{g:]Q2HQHd!{h/JQHd!s9$!wc$e!{v&]!{v0SHf!{y%QHd!t,$O2SHgQ1oQ1~QHdQ!5H2&Hh!|33_!|3->!|35SHiO2SHjO2SHkO2SHlO2fMQ2qQHeQHlQ2q!#5jK!u9%;!tv$rQHdO1SHm!s4$sQ2t!u[%O3SHnQHhO2SHo!'t5$qQHmQHog03W@Q4>!vS&!u]$2^g03XXSHp!s<'cQ3nQDhQ!s8,bQ3kQDg!s8-aQ7>QGs!s8-^QBJQH`!s8-[QAxQH]!s8-XQAWQHZ!s8-UQA6QHW!s8-RQ@dQHT!s8-OQ@CQHQ!s8-LQ?rQHN!s8-IQ?QQHK!s8-FQ?0QHH!s8-CQ>^QHE!s8-@Q>=QHB!s8+!s>&=FQH?g03Yi!s7%O!3Vx$oQ!09_2!#`'&G!&C]%O2O2g03[8SHqQ:s!#`I;>!#53'rO2O2Q:!1~{$!0:8,!sC$sO2SHtQ4rQHsQDuO!#Sg'f0Q3t!#Y4%!si$6Q=np+02\f2!+h]%!s^+=!z:$!0\a$!s<-!0:b$HvQ=qQHtQHu!sB-s!+h9$Ht!+h9BHsQH!07?&!t|%w!09p$Q!07',H!/`3<>3Q!00u,8O2SH!3`y$f5O3SHy!#>w,!+d??2!+d?&!+dE%Q=W!#RP+DvQDx!wQ&H?O2!vV'>O2O6O8!xI&!/z|2!xI+v!xI,Q!xDD!#9~%z!xD1>=!v<&{!w$&EA!x::z!x:$>S!x:2!s^'>PO2SH!4~$%!s<,!/|#$H}!x:${QH|!sB-!/{t%H{!x:IHw!/{t%!/zq,H}!x/=XQ>[Q!wo^>I!wo,EBQED!wo'BO2SH~!v6'AO2SI0!wu/!/j>1!wu+w!wuN!#>J%I1!wu2^!wu%I2!wu'T!wu9!s_$6Q>t!wu1!s^+>qO2SI!+&P%!s<,!/kA$I4Q=qQI2QI3!sB-!/k6%I2!wuMqQ>wQ!/j3,I4!wu=yQ>|!wu`j!wu-UQEW!wu'EO2SI5!wu'DO2SI6!wu-!/YX2!wu+x!wuO!#>v$I7!wu1?0!wu&8!wu'g!wu:7!wu$?F!wu2!s^'?CO2SI!2$q%!s<,!/Z[$I:!wu$8QI9!sB-!/ZP%I8!wuL!/ZP$!/YM,I!/-F<?KQ?N!wu_?<!wu-hQEj!wu'HO2SI;!wu'GO2SI<!wu/!/Hr1!wu+y!wuO!#G:$I=!wu2Q!wu&>!wu'z!wu:=!wu%g!wu2!s^'?dO2SI?!wu&!s<+!/Iu$I@!wu$>QI?!sB-!/Ij%I>!wuMdQ?jQ!/Hg,I@!wu=lQ?o!wu`]!wu-{QE}!wu'KO2SIA!wu'JO2SIB!wu-!/8?2!wu+z!wuO!#K^$IC!wu2r!wu&D!vc&F>!wu:C!wu$@8!wu2!s^'@5O2SI!5]%%!s<,!/9B$IF!wu$DQIE!sB-!/97%ID!wuL!/97$!/84,I!,=u<@=Q@@!wu`}!wu,F?QFA!wu'NO2SI!$^+&HMO2SIH!wu/!/#Y1!wu+{!wuO!#P&$II!wu1@C!wu&J!wu'Q!wu:I!wu%Y!wu2!s^'@VO2SIK!wu&!s<+!/$\$IL!wu$JQIK!sB-!/$Q%IJ!wuMVQ@\Q!/#N,IL!wu=^Q@a!wu_@O!wu-RQFT!wu'QO2SI!';'&HPO2SIN!wu/!-ns1!wu+|!#DHN!#TN$IO!wu2d!wu&P!wu'd!wu:O!wu%z!wu2!s^'@wO2SIQ!wu&!s<+!-ov$IR!wu$PQIQ!sB-!-ok%IP!wuMwQ@}Q!-nh,IR!wu<A0QA3!wu`p!wu-eQFg!wu'TO2SIS!wu'SO2SIT!wu-!-^52!wu+}!wuO!#Xr$IU!wu1A6!wu&V!wu'w!wu:U!wu$AL!wu2!s^'AIO2SI!+JK%!s<,!-_8$IX!wu$VQIW!sB-!-_,%IV!wuL!-_,$!-^&,IX!wu=QQAT!wu_AB!wu-xQFz!wu'WO2SIY!wu'VO2SIZ!wu/!-MO1!wu+~!wuO!#]>$I[!wu2W!wu&\!vc&G;!wu:[!wu%m!wu2!s^'AjO2SI]!wu&!s<+!-NR$I^!wu$\QI]!sB-!-NG%I\!wuMjQApQ!-MD,I^!wu=rQAu!wu`c!wu,G<QG>!wu'ZO2SI_!wu'YO2SI`!wu-!-<i2!wu'H0!wuO!#ab$Ia!wu2x!wu&b!wu'N!wu:a!wu$B?!wu2!s^'B<O2SIc!wu&!s<+!-=l$Id!wu$bQIc!sB-!-=a%Ib!wuL!-=a$!-<^,I!,@Q<BDQBG!wu_B5!wu-OQGQ!w=']O2SIe!wu'\O2SIf!wu/!-+'1!wu+1!wuO!#N6%g!wu1BJ!wu&h!wu'a!wu:g!wu%`!wu2!s^'B!u;$!1$J%!s<,!#;x%j!wu$hQIi!sB-!-+{%Ih!wuM]QBcQ!-'x,Ij!wu=eQBh!wu`V!wu-bQGd!w='`O2SIk!wu'_O2SIl!wu/!,vT1!wu+2!wuO!$C\$Im!wu17>!wu&n!vc&H3!wu:m!wu%w!wu2!s^'BtO2SIo!wu&!s<+!,wW$Ip!wu$nQI!sB/!,wL%In!wuMtQBzQ!,vI,Ip!wu=|QC0!wu_<!#?Q,H4QH6QG!v''GrO2SIq!wj-!,ev1!$H/+gO2SIr!wm2Ir!wH,3k!wH&s!v6&!sh'!$A,%It!wW1!&++$!+Ri%IuO6QCDp+027!wZ,!sp'CAO2SIv!wZ&!s<+!,fi$Iw!wZ$sQIv!sB-!,fN%Is!wZL!,fN$!,dj,Iw!wZ<CMQCPf0QHxp!,_r&Ix!wg\!$$\$=6Q!1:602WO3SI!xf/KSIz!x:']!w@$pQIt!$D|,!sq&C;QC<!18#-!sq%{!sq/Q1pQC!'vw$eQIrQIuO6SI|!xw,!,U/0!xw,hO2SI}!xw3}!xw-n!xw&~!xw-n!xw,J0!xw93_O2SJ1O6QCb!xw2!sp'C!sI$2!xw&!s<+!#AV$J3!xw$~QJ2!sB-!,Uo%I~!xwM_QCeQ!,Tl,J3!xw=gQCiQ!xjdCYQCZQ!xZ2J4!xZ3J0!xZ6\QC]Q!xJ6_!xJ'}QJ1O6SJ5O8O5Q2qQHnQHhQ2x!#vQ$!#r2$TSJ6QHc!$@l%CUQDhQJ6QHb!s8'3QDg!s8$a!$a~&lQGs!s8$^!s8'MQH`!s8$[!%&8&{QH]!s8$X!s8'ZQHZ!s8$U!s8'9QHW!s8$R!&,4&gQHT!s8$O!s8'FQHQ!s8$L!s8&?uQHN!s8$I!s8'TQHK!s8$!&e~'3QHH!s8$C!s8&>aQHE!s8$@!s8'@QHBQJ6!#ur%!s;%=JQH?p+02k!3+#0!s$3SJ7!,T,$!vt$fQHkQ2!3&>+f!+]D$SJ8!3&;,SJ!323&!sJ+eO2SJ:Q1GQ3PO1SJ;O3SJ<!sL3jO2SJ=QC3O3SJ>!sD3kO2SJ?Q!5&^+CxO2O1SJ@O3SJA!sU3ZO2SJBQ1G!38Z,SJCO3SJD!sR24<O2SJE!3+&$JF!sp3[O2SJG!sp$YO1SJHO3SJI!sL3WO2SJJ!tm$|O1SJKO3SJL!sL3!~;$MQ1G!,J-$3SJN!sI3`O2SJO!vJ$[O1SJPO3SJQ!sL3bO2SJR!v+%Q3d!#9Y$JSO1SJTO3SJU!sW3dO2SJV!sW&1JQ3P!4rI%!s`%WO!5D<$SJXO1SJYO3SJZ!sj3XO2SJ[!sj6!2~[+!sm+\O1SJ]O3SJ^!sm3gO2SJ_!u{$!,QF&SJ`O3SJa!sN0]O2SJbQ1GQCwO1SJcO3SJ!u>$!yf$fO2SJ!sr$hO2SJiO2SJ!yY$!y@$lO2SJmO2SJnO2SJoO2SJp!~g$\eSJqQ1=QJ8!+h1-3<!+h1-Jrg03]CSJsQD!&16'1!{L+fYQ2Y!1<'$1=!{b,2SJtO6QJ9Q!4W_+1SO!4W^1!|7'pB012LQJt!ul'!sT+!sI+eQ1@f!+Xm$f0O6i2c1ApB212cQ2qQJ<QJpQ!uC&:!uC&JrQ!u'&!$G`$1QJ;fYQ2e!t}+J;O2SJuO6QJ<!tw&J;!tq/J;!tk,u!tk&J;!s=$!t_'e!t_%!tZ->QJo!tZ'=!tZ4!$HP$1QC3fYQ2j!tZ+C3O2SJvO6QJ>!tZ&C3!tZ/C3!tZ,v!tZ&C3!s=$!tZ'j!tZ4AQJn!tZ'?!tZ4k!v6'@fYQ2k!v6,@O2SJwO6QJA!v6'@!v60@!tZ,w!v6'@!s=$!tZ'k!tZ4DQJm!tZ'B!tZ4Z!tZ'CfYQ2Z!tZ,CO2SJxO6QJD!tZ'C!tZ0C!tZ,x!tZ'C!s=$!tZ'Z!tZ4FQJl!zY'!$72%!5Wa$!z]-M!s~'p+03:QJEfUQ4<Q4G!,;=$Q4<Q2m!#AP$O6!s|$IQJk!uX'G!uX4[!uX'HfYQ2[!uX,HO2SJyO6QJI!uX'H!uX0H!uX,y!uX'H!s=$!uX'[!uX4LQJj!tZ'J!tZ4W!tZ'KfYQ2W!tZ,KO2SJzO6QJL!tZ'K!tZ0K!tZ,z!tZ'K!s=$!tZ'W!tZ4NQJi!tZ'M!tZ4_!#3Y'Q2N!#3X$_!#3X,!3Be%SJ{O6QJN!#3W'!,aN$!#3V/!#9B%!tn'{!#3U'!sR&!sG'!tx'_!tx4QQJh!tx'O!tx4`!vT'PfYQ2`!vT,PO2SJ|O6QJQ!vT'P!vT0P!td,|!vT'P!s=$!tZ'`!tZ4UQJg!tZ'R!tZ4b!vT,3dO1SJ}fYQ2b!tb,}!zU$!t:&RQJ}!+pt'J}!tj0T!tj+!4gS0Q3dQJSQ!4g=f==Q65!$b=%==Q5A!3UT'!$MdJ!,sV$cO2SJ~Q1JQJ!1eC%!$Mv>8!ut'}!u[$!w0'b!w04ZQJf!w0'V!w04d!w0-XO1SK0fYQ2d!w0+K0!w0/VQK0!w0+K0!w00Y!w0<XQJX!w00!$l?A!$fDElQ5YO3!w>,!s=+!4-]$8V!wM%3!sM$!wTH!s+$!4;Z2Q8C!5ED$!#A@$8CQ!#Ay'!wc'!$fH$Q!4;X0!wd+K!v7%!wd'd!wd4^QJe!wd'[!wd4X!wd,!#Bj-!3X+11NO2SK!#Bu,K2O1SK3fYQ2X!x8,3!x8/[QK3!x8,!#<z/J]!x8;K2QJ\!x83!$lgA!x;E!x&27S!3_50!6yl&!,XY%!xfC7S!xfW!s+$!$lI,!xo+!xd%49f2Q!w$-!s@/Q36f2!s@+!y,1!$lO&!3]s,!4B#-3!yJ93!wI$!yJ'X!yJ4aQJd!yJ'_!yJ4g!#7n&`fYQ2g!#62+`O2SK4O6QJa!#6&&`!xf0`!xf+K4!y>'`!s=$!tZ'g!tZ0!tQ&b!tQ4]!tQ'cfYQ2]!tQ,cO2SK5O6QJd!tQ'c!tQ0c!tQ,5!tQ'c!s=$!tQ']!tQ/!-#0>QH!20L$HgQHjQ2q!5Ih$QHdQ!1dK$H>O5Q!5JW&QHdQ!1ED$HAO5SK6!s@1^!s@$DO5SK7!s@0!0rf$HGO5SK8!s@1Q!s@$JO5SK9!s@1r!s@$MO5SK:!s@0!02x$HPO5SK;!s@1d!s@$SO5SK<!s@0!/`B$HVO5SK=!s@1W!s@$YO5SK>!s@1x!s@$\O5SK?!s@0!-xI$H_O5SK@!s=,!-dE$GrO5SKAO2SKBO2SKCO2SKDO2SKEO2SKFO2SKGO2SKHO2SKIO2SKJO2SKKO2g03^MSKL!sv$c!wH+!$Q8%!s>&b!s>-kQDg!s>'a!s>,!$QD$!s>&^!s>,!$QJ$!s>&[!s>,!$QP$!s>&X!s>-WQHZ!s>'U!s>-6QHW!s>'R!s>,!$Qb$!s>&O!s>-CQHQ!s>'L!s>,!$Qn$!s>&I!s>-QQHK!s>'F!s>-0QHH!s>'C!s>,!$R$$!s>&@!s>-=QHBg03_aSKM!,E[+=!sy-2l!,cm$a=SKN!#7$$!s-&O2SKOO1SKPQ54Q!s1%QQ2VQ3Vp,2spQ!4|?'SKRQ54!s3$g03agSKSg03bVSKTf0f1g03cESKU!1ab$co!s-%d!3r/$3!xd$eCSK!#6P$nO2O3SKWQ!s6%;!s6&XQKXQ1EQ!5?k+3emQ3VQ2N!,E1+!5IH${g03f^SKYg03g;SKZg03gXSK[f1O:SK\Q54!,iR%!tV$h9!tP$ha!uk&O1SK]g03iISK^Q3VQ!sg$ioSK_!t>:QKYQKZQK[QKTf0QKXO<SK`QK`O4i2d3lm!5>x$dQ5KO3dO7i2e7fv_li!2YL%ei2f8hyp!s8,f!#9P%!wo$O3e!-XK&UQ=V!54p+frO3SKa!#8l-SK!1>h&=ZQ=\!51?+!sR%c!sR/QDweSKdO9QKbQKd!s^&>GQ>HQ!s|3!%1Z,EB!sP'KQ>MQ!sz2ECeSKfQH~QI0!%+T4!+pV$>=O2SKgQ1pQEAQ=!2Y%%012Y!t$&!#H4@!%+1V!+nH$>!&3aH!+WA$!+p]'!#HoF!uR%>5Q>YO2!s1$ZQ>!3~t&!%$@;21Q!u}%>P!u}&e!vX'O=!w\1hQ>i!w\4h!w\-!0q>&>lQ>n!w\4VeSKiQI5QI6O6SKj!w_:^O2SKk!w_$T!w_~!w_5d!w_Ik!w_^z!w_&{!w_J!u}$>q!w_+!v[&!w_2?:Q?;!w_4l!w_-!05;&?>Q?@!w_4ieSKmQI;QI<O6SKn!w_9?0O2SKo!w_$g!w_~!w_4!+0Q,!sS?!+/>$!w_Y?L!w_%?M!w_J!$KO$C!w_,!v[%!w_3[Q?\!w_4!#~Y,E{!sP'_Q?a!w_4|eSKqQIAQIBO6SKr!w_:QO2SKs!w_$z!w_~!w_5W!w_I^!w_^!&|Q%?n!w_J!u}$?d!w_,!v[%!w_3{Q?|!w_4t!v~,F?!sP&@0Q@2!w_3F@eSKuQIGQIHO6SKv!w_:rO2SKwQ!'bE$!w_~!w_4w!w_I~!w_]@!55~%@?!w_J!u}$@5!w_,!v[%!w_2@MQ@N!w_4x!w_-R!sP'QQ@S!w_4SeSKyQIMQINO6SKz!w_9@CO2SK{!w_$Q!w_~!w_4@!+tAH!'D{$!w_Z_!w_&`!w_J!u}$@V!w_,!v[%!w_3nQ@o!w_4|!w_-!#DO&@rQ@t!w_4feSK}QISQITO6SK~!w_:dO2SL0!w_$d!w_~!w_5j!w_Iq!w_]A!&m4%A2!w_I!u}%@w!w_,!v[%!w_2A@QAA!w_3L1!w_-x!sP'DQAF!w_4yeSL2QIYQIZO6SL3!w_9A6O2SL4!w_$w!w_~!w_4!&mj,!sS?!&lW$!w_ZR!w_&S!w_J!u}$AI!w_,!v[%!w_3aQAb!w_4!$G\-<!sP'eQAg!w_3G=eSL6QI_QI`O6SL7!w_:WO2SL8Q!&YU$!w_~!w_4]!w_Id!w_^s!w_&t!w_J!u}$Aj!w_,!v[%!w_2B3QB4!w_49!w_-O!sP'7QB9!w_4PeSL:QIeQIfO6SL;!w_:xO2SL<!w_$N!w_~!w_5~!w_H!&8k$!w_YBE!w_%BF!w_J!u}$B<!w_,!v[%!w_3TQBU!w_4=!w_-!#VW&BXQBZ!w_4ceSL>QIkQIlO6SL?!w_9BJO2SL@!w_$a!w_~!w_4!%vq,!w_@W!w_^f!w_&g!w_J!u}$B]!w_,!v[%!w_2<lQ<!#>;3LA!v~,H!/9O&BoQBq!w_3H5eSLBQGtQIqO6SLC!w_97>O2SLDQ!%_j$!w_~!w_3<!#>;H!%YQ$!w_Z!'1M%B~!w_J!u}$Bt!w_+!v[&!w_+IzQI!#B\']!vf03kO2SLEQ!$K/$!vf0!%h6`!%h'W!#uL$fQ5V!%bi%!+c#'CKO7SLF!%dE_!,N\%!t3'=3O3SLG!x=H!s[%LG!-}7$LH!xK2!%iCO!wB%5aQ6!,Ts$!59W$O2SLI!w^'[Q1Jf2!/2z$L!,=`+LJ!-{z$LKQ=!$un%!%i_61!4^o$p+02iO3SLL!yG4!x^$CA!~$,!$P,$!yG+J4QJ5!yG:nO2SLMQ!$Kt$!yGn!xKqC5O3SLN!xKON!xK&O!xK_!x25mO2SLP!x2,P!x2&Q!x2<Q!wx6!w7$C_!wx,!$O[$O=Q2qQK6QK!#q4'c!#x?'!#t42!s>,!#t40!s>+!#t41!s>+!#t41!s>+!#t41!s>,!#t40!s>,!#t40!s>+!#t41!s>,!#t40!s>+!#t41!s>,!#t40!s>,!#t40!s>+!#t4%M!#t4%!2:A$!sA%KPQKQQ!#s,+QKSQ!#r{$QK!yE$!#rO+rO2O3SLRQLRQ!#rO,QK\QK]Q!#qI&Q!#qDJLRO<SLSQL!+o&&!#q='!s4$e!s+$!#p~&!u%$O3eQKeQKfO9!s-%QKhQ!#jQ7>P!#jQ$LTQ!#jQ$>=!#<#~!#<#%!#n]$!#jQO>C!#<#TZ!#jQ/Y!#<#F!u}$>q!u}&!#jQ/!vf%lQ!#iX7>P!#iX$LU!vf$g!vf~!vf4!#iXO!vfY!#iX-!vfH!u}$?C!vf,!#iX+!vf%pQ!#h_7>P!#h_$LV!vf$z!vf~!vf5!#h_N!vfZ!#h_,!vfH!u}$?d!vf,!#h_+!vf%tQ!#gf7>P!#gf$LWQ!#gf$!vf~!vf4!#gfN!vfY!#gf-!vfH!u}$@5!vf,!#gf+!vf%xQ!#fm7>P!#fm$LX!vf$Q!vf~!vf4!#fmO!vfZ!#fm,!vfH!u}$@V!vf,!#fm+!vf%|Q!#et7>P!#et%Y!vf$d!vf~!vf5!#etN!vfY!#et-!vfH!u}$@w!vf,!#et+!vf$L1Q!#d{7>P!#d{%Z!vf$w!vf~!vf4!#d{O!vfZ!#d{,!vfH!u}$AI!vf,!#d{+!vf%5Q!#d&7>P!#d&%!&\b$;!vf~!vf5!#d&N!vfZ!#d&,!vfH!u}$Aj!vf,!#d&+!vf%9Q!#c17>P!#c1%\!vf$N!vf~!vf5!#c1N!vfY!#c1-!vfH!u}$B<!vf,!#c1+!vf%=Q!#b87>P!#b8%!&_?&!vf~!vf3!#b8O!vfZ!#b8,!vfH!&]Y&!vf+!#b8+!vf%AQ!#a?7>P!#a?%^Q!#a?$!vf~!vf3!#a?O!vfZ!#a?,!vfH!u}$Bt!vf+!#a?,!vf$!#a?:>P!#a?%_Q!#a?$!vf0!#Zv~!#ZvC!w3%!#`5I!#`#$!w3-!#ZZX>LQ!#_\&LKQ>E!wA&!#ZEE!v^$CA!{/,!#_?+!wG$!#_?:>P!#_?%`Q!#_?$!wG~!wGY!#_1H!#^{$!wGh!#^q%LQ!wGP!v^$C_!wG,!#^f/7QKJ!#^f,!$We%!#^f3!s>+!#^f1!s>'!#^f2!s>'!#^f2!s>'!#^f2!s>+!#^f1!s>+!#^f1!s>'!#^f2!s>+!#^f1!s>'!#^f2!s>+!#^f1!s>+!#^f$M!#^f&!uQ-!#^NMv!#^N$aQLa!#^NgaO<SLbQLb!#^NF^Q>^O3eQKhQKiO9!s-%!#Zf<q!#Zf%!,T#&>^!#96~!#96&kQ!#ZfSd!#96T{!#Zf/z!#96F!,RA&!u}%!#Zf/!vf%!#Zf:q!#Zf%dQ!#Zf%!vf~!vf3!#ZfO!vfY!#Zf,!vfH!u}$?d!vf,!#Zf+!vf%!#Zf:q!#Zf%eQ!#Zf%!vf~!vf3!#ZfO!vfX!#Zf-!vfH!1cH$5!vf,!#Zf+!vf%!#Zf:q!#Zf%fQ!#Zf%!vf~!vf2!#ZfP!vfY!#Zf,!vfH!u}$@V!vf,!#Zf+!vf%!#Zf:q!#Zf%gQ!#Zf%!vf~!vf3!#ZfO!vfX!#Zf-!vfH!u}$@w!vf,!#Zf+!vf$!#Zf;q!#Zf%hQ!#Zf%!vf~!vf2!#ZfP!vfY!#Zf,!vfH!'w&$I!vf,!#Zf+!vf%!#Zf:q!#Zf%iQ!#Zf%!vf~!vf3!#ZfO!vfY!#Zf,!vfH!u}$Aj!vf,!#Zf+!vf%!#Zf:q!#Zf%jQ!#Zf%!vf~!vf3!#ZfO!vfX!#Zf-!vfH!u}$B<!vf,!#Zf+!vf%!#Zf:q!#Zf%kQ!#Zf%!vf~!vf2!#ZfP!vfY!#Zf,!vfH!u}$B]!vf,!#Zf+!vf%!#Zf:q!#Zf%lQ!#Zf%!vf~!vf2!#ZfP!vfY!#Zf,!vfH!u}$Bt!vf+!#Zf,!vf$!#Zf;q!#Zf%mQ!#Zf%!vf/!#VE~!#VED!w3$!#ZfP!w3,!#VEYm!#Zf/f!wA&!#VEE!v^$CA!{/,!#Zf+!wG$!#Zf;q!#Zf%nQ!#Zf%!wG~!wGX!#ZfO!wGg!#Zf,!wGN!v^$C_!wG,!#Zf/8QKI!#Zf+!%33&!#Zf2!s>,!#Zf0!s>+!#Zf1!s>+!#Zf1!s>+!#Zf1!s>,!#Zf0!s>,!#Zf0!s>+!#Zf1!s>,!#Zf0!s>+!#Zf1!s>,!#Zf$!#ZN$FQ!2z#$!sA%!#ZNM{!#ZN$oQLo!#ZNgoO<SLpQLp!#ZNE!u%$O3eQKlQKmO9!s-%!#Vf;?C!#Vf%qQ!#Vf$?0!#8v~!#8v%!#Yy$!#VfO?6!#8vS?M!#Vf-?L!#8vF!u}$?d!u}&!#Vf/!vf%!#Vf9?C!#Vf%rQ!#Vf$!vf~!vf4!#VfN!vfY!#Vf,!vfI!u}$@5!vf,!#Vf+!vf%!#Vf9?C!#Vf%!+\{$Q!vf~!vf4!#VfO!vfZ!#Vf+!vfI!u}$@V!vf,!#Vf+!vf%!#Vf9?C!#Vf%t!vf$d!vf~!vf5!#VfN!vfY!#Vf,!vfI!u}$@w!vf,!#Vf+!vf$!#Vf:?C!#Vf%u!vf$w!vf~!vf4!#VfO!vfZ!#Vf+!vfI!u}$AI!vf,!#Vf+!vf%!#Vf9?C!#Vf%vQ!#Vf$!vf~!vf4!#VfN!vfZ!#Vf+!vfI!u}$Aj!vf,!#Vf+!vf%!#Vf9?C!#Vf%w!vf$N!vf~!vf5!#VfN!vfY!#Vf,!vfI!u}$B<!vf,!#Vf+!vf%!#Vf9?C!#Vf%x!vf$a!vf~!vf4!#VfO!vfZ!#Vf+!vfI!u}$B]!vf,!#Vf+!vf%!#Vf9?C!#Vf%yQ!#Vf$!vf~!vf3!#VfO!vfZ!#Vf+!vfI!u}$Bt!vf+!#Vf,!vf$!#Vf:?C!#Vf%zQ!#Vf$!vf0!#RE~!#REC!w3%!#VfO!w3-!#REX??!#Vf-?8!wA&!#REE!v^$CA!{/,!#Vf+!wG$!#Vf:?C!#Vf%{Q!#Vf$!wG~!wGY!#VfN!wGh!#Vf+!wGO!v^$C_!wG,!#Vf/9QKH!#Vf,!%bY%!#Vf3!s>+!#Vf1!s>'!#Vf2!s>'!#Vf2!s>'!#Vf2!s>+!#Vf1!s>+!#Vf1!s>'!#Vf2!s>+!#Vf1!s>'!#Vf%M!#Vf&Q!sA,!#VNL<0!#VN$|QL|!#VNg|O<SL}QL}!#VNFQQ?QO3eQKpQKqO9!s-%!#Rf<d!#Rf%~Q!#Rf%Q!#8^~!#8^&!#Uy$!#RfOW!#8^Tn!#Rf/m!#8^F!u}$@!-Rl$!#Rf1!vf%!#Rf:d!#Rf$M!%AD$Q!vf~!vf4!#RfP!vfY!#Rf,!vfG!u}%@V!vf,!#Rf+!vf%!#Rf:d!#Rf$M!s4$Fd!vf~!vf5!#RfO!vfX!#Rf-!vfH!s_$@w!vf,!#Rf+!vf$!#Rf;d!#Rf$M!t=$Fw!vf~!vf4!#RfP!vfY!#Rf,!vfH!sT%I!vf,!#Rf+!vf%!#Rf:d!#Rf$M3Q!#Rf%!vf~!vf3!#RfO!vfY!#Rf,!vfH!u}$Aj!vf,!#Rf+!vf%!#Rf:d!#Rf$M4Q!#Rf%!vf~!vf3!#RfO!vfX!#Rf-!vfH!u}$B<!vf,!#Rf+!vf%!#Rf:d!#Rf$M!,&+$a!vf~!vf4!#RfP!vfY!#Rf,!vfH!u}$B]!vf,!#Rf+!vf%!#Rf:d!#Rf$M6Q!#Rf%!vf~!vf2!#RfP!vfY!#Rf,!vfH!u}$Bt!vf+!#Rf,!vf$!#Rf;d!#Rf$M7Q!#Rf%!vf/!#NE~!#NED!w3$!#RfP!w3,!#NEY`!#Rf/!$bQ&!#NED!v^%CA!{/,!#Rf+!wG$!#Rf;d!#Rf$M8Q!#Rf%!wG~!wGX!#RfO!wGg!#Rf,!wGN!v^$C_!wG,!#Rf/:QKG!#Rf,!&6#%!#Rf3!s>+!#Rf1!s>'!#Rf2!s>'!#Rf2!s>'!#Rf2!s>+!#Rf1!s>+!#Rf1!s>'!#Rf2!s>+!#Rf$M!#Rf&r!sA,!#RNL5iO2O3SM9QM9!#RNfM9O<SM:QM:!#RNFrQ?rO3eQKtQKuO9!s-%!#Nf;@!-E[%M;Q!#Nf%r!#8F~!#8F&~Q!#NfSw!#8FS@?!#Nf-@>!#8FF!u}$@!3WN$!#Nf1!vf%!#Nf9@!-,B%M<Q!#Nf%!vf~!vf3!#NfO!vfX!#Nf,!vfI!u}$@w!vf,!#Nf+!vf$!#Nf:@!,l7%M=Q!#Nf%!vf~!vf2!#NfP!vfY!#Nf+!vfI!u}$AI!vf,!#Nf+!vf%!#Nf9@!,R:%M>Q!#Nf%!vf~!vf3!#NfO!vfY!#Nf+!vfI!u}$Aj!vf,!#Nf+!vf%!#Nf9@!,7K%M?Q!#Nf%!vf~!vf3!#NfO!vfX!#Nf,!vfI!u}$B<!vf,!#Nf+!vf%!#Nf9@!+sj%M!%i0&!vf~!vf3!#NfP!vfY!#Nf+!vfI!%i0&!vf+!#Nf+!vf%!#Nf9@!+W?%MAQ!#Nf%!vf~!vf2!#NfP!vfY!#Nf+!vfI!u}$Bt!vf+!#Nf,!vf$!#Nf:@5!#Nf%BQ!#Nf%!vf/!#JE~!#JED!w3$!#NfPw!#JEa@1!#Nf/yO!#JEK!v^$CA!{/,!#Nf+!wG$!#Nf:@5!#Nf%CQ!#Nf%!wG~!wGX!#NfO!wGg!#Nf,!wGN!v^$C_!wG,!#Nf/;QKF!#Nf+!&]M&!#Nf2!s>,!#Nf0!s>+!#Nf1!s>+!#Nf1!s>+!#Nf1!s>,!#Nf0!s>,!#Nf0!s>+!#Nf%!#NN$OQ!3cc$!sA%!#yvM7!#NN$DQMD!#NNgDO<SMEQME!#NNE!u%$O3eQKxQKyO9!s-%!#Jf<!3PW$SMFQ!#Jf$@C!#8-~!#8-%!#My$!#JfO!#N{'!#8-M`!#Jf/_!#8-F!u}$@w!u}&!#Jf/!vf$!#Jf;!3>b$SMG!vf$w!vf~!vf4!#JfO!vfZ!#Jf,!vfH!-4+&!vf+!#Jf+!vf%!#Jf:!3+m$SM!,O0$;!vf~!vf5!#JfN!vfZ!#Jf,!vfH!u}$Aj!vf,!#Jf+!vf%!#Jf:!2rx$SMI!vf$N!vf~!vf5!#JfN!vfY!#Jf-!vfH!u}$B<!vf,!#Jf+!vf%!#Jf:!2a'$SM!,Qe$a!vf~!vf4!#JfO!vfZ!#Jf,!vfH!,P#$]!vf,!#Jf+!vf%!#Jf:!2RE$SMKQ!#Jf$!vf~!vf3!#JfO!vfZ!#Jf,!vfH!u}$Bt!vf+!#Jf,!vf$!#Jf;!2@S$SMLQ!#Jf$!vf0!#FE~!#FEC!w3%!#JfO!w3-!#FEYR!#Jf-@KO!#FEK!v^$CA!{/,!#Jf+!wG$!#Jf;!2-D$SM!&1w&!wG~!wGY!#JfN!wGh!#Jf+!wGO!&1F&!wG+!#Jf/<QKE!#Jf,!'$s%!#Jf3!s>+!#Jf1!s>'!#Jf2!s>'!#Jf2!s>'!#Jf2!s>+!#Jf1!s>+!#Jf$M!#Jf&!'&n+!#JNN;!#JN$NQMN!#JNgNO<SMOQMO!#JNFdQ@dO3eQK|QK}O9!s-%!#Ff<w!#Ff%PQ!#Ff%d!#7n~!#7n&q!#FfTj!#7nSA2!#Ff-A1!#7nF!u}$AI!u}&!#Ff/!vf%!#Ff:w!#Ff%QQ!#Ff%!vf~!vf3!#FfO!vfY!#Ff+!vfI!u}$Aj!vf,!#Ff+!vf%!#Ff:w!#Ff%RQ!#Ff%!vf~!vf3!#FfO!vfX!#Ff,!vfI!u}$B<!vf,!#Ff+!vf%!#Ff:w!#Ff%SQ!#Ff%!vf~!vf2!#FfP!vfY!#Ff+!vfI!35{$]!vf,!#Ff+!vf%!#Ff:w!#Ff%TQ!#Ff%!vf~!vf2!#FfP!vfY!#Ff+!vfI!u}$Bt!vf+!#Ff,!vf$!#Ff;w!#Ff%UQ!#Ff%!vf/!#BE~!#BEDq!#FfTj!#BEbs!#Ff/lO!#BEK!v^$CA!{/,!#Ff+!wG$!#Ff;w!#Ff%VQ!#Ff%!wG~!wGX!#FfO!wGg!#Ff,!wGN!v^$C_!wG,!#Ff/=QKD!#Ff+!'HA&!#Ff2!s>,!#Ff0!s>+!#Ff1!s>+!#Ff1!s>+!#Ff1!s>,!#Ff$!#FN$UQ!3{I$!sA%!#FNM?!#FN$WQMW!#FNgWO<SMXQMX!#FNE!u%$O3eQL1QL2O9!s-%!#Bf;AI!#Bf%YQ!#Bf$A6!#7V~!#7V%!#Ey$!#BfO!#F{'!#7VMS!#Bf/R!#7VF!u}$Aj!u}&!#Bf-!vf&!#Bf9AI!#Bf%Z!vf$N!vf~!vf5!#BfN!vfY!#Bf-!vfH!u}$B<!vf,!#Bf'!vf&!#Bf9AI!#Bf%!,r:%!vf~!vf4!#BfO!vfZ!#Bf,!vfH!,up&!vf+!#Bf'!vf&!#Bf9AI!#Bf%\Q!#Bf$!vf~!vf3!#BfO!vfZ!#Bf,!vfH!&<V$t!vf+!#Bf+!vf%!#Bf:AI!#Bf%]Q!#Bf$!vf0!#>E~!#>EC!w3%!#BfO!w3-!#>EXAE!#Bf-A>!#>EL!v^$CA!{/,!#Bf'!wG%!#Bf:AI!#Bf%^Q!#Bf$!wG~!wGY!#BfN!wGh!#Bf+!wGO!v^$C_!wG,!#Bf/>QKC!#Bf,!'cg%!#Bf3!s>+!#Bf1!s>'!#Bf2!s>'!#Bf2!s>'!#Bf%M!#Bf&W!sA,!$TnMb!#BN$_QM_!#BNg_O<SM`QM`!#BNFWQAWO3eQL5QL6O9!s-%!#>f<j!#>f%aQ!#>f%W!#7>~!#7>&d!#>fT]!#7>Tt!#>f/s!#7>F!u}$B<!u}&!#>f/!vf%!#>f:j!#>f%bQ!#>f%!vf~!vf2!#>fP!vfY!#>f,!vfH!u}$B]!vf,!#>f+!vf%!#>f:j!#>f%cQ!#>f%!vf~!vf2!#>fP!vfY!#>f,!vfH!u}$Bt!vf+!#>f,!vf$!#>f;j!#>f%dQ!#>f%W!#:E~!#:EOd!#>fT]!#:Ebf!#>f/_!#:EL!v^$CA!{/,!#>f+!wG$!#>f;j!#>f%eQ!#>f%!wG~!wGX!#>fO!wGg!#>f,!wGN!v^$C_!wG,!#>f/?QKB!#>f,!'{5%!#>f3!s>+!#>f1!s>'!#>f2!s>'!#>f%M!#>f&x!sA,!#YvMF!#>N$fQMf!#>NgfO<SMgQMg!#>NFxQAxO3eQL9QL:O9!s-%!#:f;B<!#:f%hQ!#:f%x!#6~~!#6~%!#=y$!#:fP~!#6~SBF!#:f-BE!#6~F!3km$]!u}&!#:f/!vf%!#:f9B<!#:f%iQ!#:f%!vf~!vf2!#:fP!vfY!#:f+!vfI!u}$Bt!vf+!#:f,!vf$!#:f:B<!#:f%jQ!#:f%x!#6E~!#6EN!w3%!#:fP~!#6EaB8!#:f-B1!#6EL!v^$CA!{/,!#:f+!wG$!#:f:B<!#:f%kQ!#:f%!wG~!wGX!#:fO!wGg!#:f+!wGO!v^$C_!wG,!#:f/@QKA!#:f+!+6[&!#:f2!s>,!#:f0!s>+!#:f%!#:N$^Q!4$z$!sA%!#:NMJ!#:N$lQMl!#:NglO<SMmQMm!#:NE!u%$O3eQL=QL>O9!s-%!#6f<]!#6f%!-8$%QBJ!#6f~!#6f&W!#6fSBP!#6fTg!#6f/f!#6fF!-6r%!u}&!#6f/!vf$!#6f;]!#6f%o!#6f%!vf0!~E~!~EFW!#6fS!w3-!~EZY!#6f/R!~EMo!#6f%!wG'!#6f,!wG$!#6f;]!#6f%p!#6f%!wG~!wGY!#6fN!wGh!#6f,!wGNp!#6f%!wG+!#6f'!#6]'!+E{&!#6]2!s>,!#6]$!#6E$aQ!3}s$!sA%!#6EL2~!#6E$qQMq!#6EgqO<SMrQMr!#6EE!u%$O3eQLAQLBO9!s-%!~]=t!~]&!,&?&7>!z<~!z<Qn!~]T<!$,4bBp!~]/<m!z<Ms!~]&!v^%!~]0!wG$!~]<t!~]&t!~]&!wG~!wGY!~]O!wGh!~],!wGOt!~]&!wG+!~]'!+UT<g!+UT$hQHiQJ7!,}a$fWf1g03j\f1Q2mQ2mQ5Lf0O5O2i2g2Hr!u,$g!s+$0!sv1i2h4HBT!3f&$hi2i3HBT!s3$i!s9%!s+-i!s>~!s>Xi2j3Hm!4Lh$j!s+$bi2k4__r!'nR$k!uh$ji2l4Hinv!s4$l!2Bj$n211100001012!s/$0!,34$bi2m3Hf!vQ%m!sSEn2H!7XJ$n!sRC!s+$2!sL'0!sL-123000i2o1!#5m$oi2p4Hsok!s4$pi2q3Hfb!s3$qi2r3Hv!s3%ri2s5Hpin!uy%si2t4Hsc!x;%!+NW$<i2u3P2'!s3$ui2v4ROD!{9%vi2w4ROD!4?a$wi2x4Hst!+Oa$xi2y4Hsd!'rd$yi2z3Hdo!s3$zi2{3Ht!tx%{i2|2H!s2%|i2}4Htt!t:%}i2~4Hsp!s4%~i303CmlpB0130i316Celems!s6$1!v2+0!w+:325Cbase!sU$!va8!sU133Cex!sS$3!sSE43Cst!sS$4!sS=i351!v'$3!7-w$!s+%!xB%!;/Z%!t8?!s^%0127i365Csta!t@%6!uqE74Cop!sT%7!uCE83Chm!sS$8!sSE93Ch!wY%9!sSE:3CBC!sS$:!sSE;3CDP!sS$;!|QD3<3CH!sS%<!|RH!uPD!s+$!uI>i3=1C!w[$=i3>3_H1!tL$>i3?2M!tX%?!uZE@2MS!sR$@!sREA3_H!s3$3A!sSEB2_H!sR$B!u_H:!sLH;!sLH!wG@!{''3Bi3C2HD!s2$C!uFED4HPB'!sT$D!sTEE3HS!sS%E!x0?F3HL'!tb$Fi3G2MF!sY$Gi3H3HAG!s3$H!sf+!|k<I3HR!{;%I!sSC!s+$=!v>+!sL4i3J2H!yl%Ji3K3Hf!y`%Ki3L3Hf!yA%L!taEM3Hmf!sS$M!vKEN3HF!sS%N!xNG!yhA2!sy$O3HB!x[%Oi3P2P!|&%Pi3Q2P2!s2$!7l`$>i3R3P1!{<%Ri3S4reg!#7w$So").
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
