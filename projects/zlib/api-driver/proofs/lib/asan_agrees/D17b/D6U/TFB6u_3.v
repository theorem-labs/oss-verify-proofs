                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_3 () := KReplay.lz_vm "#$_RC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C!tLU4D17b3D6U7TFB6u_12FI!smhKRC<!smd33FXG4Walk2DR!wD25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!y{>Z01C9!tsT2E18DSLayout6p_strm!tN>t!sB<3pow!tk@2C!yde6ZIface7arr_getC!z^r?ds_dyn_ltree_fc!wj82eq00C8!tHUPropExec4getrK!}VD!~k-!tL-4True01C!se@4BvWf!xzY:SymEx2Expr2zw!x\=add!sC=mul!tLY7BitsLib2BR!}m_6Segs6u8s6u_segs!sr_:TreesRod6uAtrees_rod_clear6u!u\Y6MemRel9!s7$_out!#4Qf3GFB!t]`6mappe!xD>subC!#4c7notK!#9BB2!|Z:x00I!|ZU6CatSim6msteps!}Ebmkst!z+f7s6u_rom!#<E;4bool00C!sF<andb!sD=negb!wc=eq!sC=6moduloK!tgA1!sFB2!tK=div!z9Y9!#3t$Tac6reg_in!tR=list!#A2-!sF81!#3}`3BRH!#<1a8dsl_SIZE!snb=p_pending_buf!|K9or00!~Q`;sub_franges!vXa6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!#>de9TreeM!s0$tree_len!toc9dsl!xQ$A!w@a8BR_cells!xx`4cell!|k<3na!}2?!sE$1!#Bkr:ds!{i'!t%s9ds_bi_buf!t$s;!t$%valid!wW`5!xB%!tmr>!vr,!ut$!z8Y!{s$em9!|m%_fcK!tur7!|s$id!ykh!}r,4toff!sxp5tsizeC!uuxfc!weidl!tnydl!xe|2!t$|3!#@S;>pow_pos_nonnegI!#N;<!#TN<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uP$!#Z#=!#@c$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#Gd>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#Ux72eq!t<8!sr-=!sr0C!yW<4find!#OZ78eq_ind_r!#Yy~e!#4ju!t-'d!t-z=ds_bl_!t+]!#U/,rApi6u;TFB_FRAME6u!#Wod!sy$:call_frame!#4z;4lxor!#`_?3!uTg6ubt_S8!sqm1!sqg7ubt_pb!srh8ubt_win!#esb8p_window!tcg9ubt_strm1!stp!x6`?CompressBlk6u_18pb_smal!}Zg;LmatchModel2p!#Xy<=mod_pos_b!#6^$!#<I=!#8gI5!t:<8eqb_spec!#;|;7reflect00!}?,5Lists7ListDef6Forall02I!#K3X!#Yv$8sidecond!#VN[!sn'c_denot!#[Tb3mkE!#^H;3app!t/c6NoVal!#g?_!#eO'tfF!ufdF0'K!x0i1K!#zQ?5Instr;branch_!sX&!tHX!#m@,4expr0;!snj2!snj!uNk3!snj9C!snc2e!#4A6!#Jv:3!#4OC5Psatz!#G+7!s{;2!s{K6!sOK4!#HR=3P!#hg$!tmL1!#7Y?3!#KF;!#L|+8!sJF6!#8IH!#KGE4!sIE5!sIE7!#9Z;9mod!#<3$!wUK5!sOK7!vGF5!#:VB1!#9f_9scs!#9gh=!t^%_of_rev!#Mn73and01C3!#|g$7tactics<f_equal_help!#3/i8!uDc7pins_ok!#T=<prod00I!t~i0K!t6A1C!xt:3nth!y\F3!sf,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#Lv<;le_preorder!vn<:comparison!v+>!sL/2!#8[dv!#vsc8vb_goals!uO<3nat!$6HW!#HO>8pb_range!#T'~fc!t+f8TreesTab>bl_!xq$!#J7$!x'd3vf1!x+df!x+&!sodrg!xu&!#73^6region!#JaZ!t],;symex!#]x$!$;|pdC!#H3_9sym!$?a%!#E2j:!w9asentry!#7oZ!uM5!#Oe`3run!xkd!uH$!t]%!#Oh;6length!$D,=N00!$;%@;bv_unsigned!sPA5bv_eq!v7`7regs_ok!sk`6s_reg!~Kd7changed!sndsr_pi!$%=Z!uJ&5sr_!#{o[!v5&inv!vyc4s_pc!sh`9mem!#E`^!v-+_log!#lE9x!#B#-!s@-6!#kR$!#t`75False!$9'3!sC%9!sC$_!#lR>tra!xQb6s!$H9$!z,b:!$8-$_sub!#D`E7!#XSS5!#Yui5!#8gi>!w;]Aux=lxor_m1_mod64!#ekn9pb_read4m!$Aj^3rdn!$CyC1!$Y3:?!s<26BvBase=bytes_le_to_Z!#56c!#AK%!y-`!#AJ&!#RE`7flat_ok!#d@<sn!#6Casok!t/@fst!#Bio3dt2!t<=orb!}wT2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6u := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6u := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6u := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := fbh_ub _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME6u <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6u_1.GFB S p PBL sp).
Local Abbreviation FI := (TFB6u_1.FI F mem0 mem S p PBL sp).
Local Abbreviation KR := (TFB6u_1.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [TFB6u_1.tfF].

(* [comment removed for export] *)
Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | arr_get bl_order_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H); [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; fb_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; change (2 ^ 2) with 4 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply SendTree6u_1.srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

(* [comment removed for export] *)
(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply bl_order_bound].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runv_open C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6 HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc s6u_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6u_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6u_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6u_1.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME6u, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6 HB.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TFB6u_1.GFB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.
Local Ltac kregs HR Hfr := unfold TFB6u_1.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K2).
Local Ltac kdw H := destruct H as (K8 & K9 & K2).
Local Ltac kregsw HR Hfr := unfold TFB6u_1.KRW; regs_of HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | repeat (rewrite (szwrap_small 16) by lia); first [reflexivity | apply mod16_congr; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6u_1.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.
(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

Definition dC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0xa0)); (addr! (AddrU.f__tr_flush_block + 0xcc)); (addr! (AddrU.f__tr_flush_block + 0xfc)); (addr! (AddrU.f__tr_flush_block + 0x100)); (addr! (AddrU.f__tr_flush_block + 0x104)); (addr! (AddrU.f__tr_flush_block + 0x1d0))] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dt2 (X : deflate_state) : bool :=
  negb (arr_get (ds_dyn_ltree_fc X) 9 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 10 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 13 =? 0).

Fixpoint anynz (X : deflate_state) (n : Z) (k : nat) : bool :=
  match k with
  | O => false
  | Datatypes.S k' => negb (arr_get (ds_dyn_ltree_fc X) n =? 0) || anynz X (n + 1) k'
  end.

Lemma detect_loop2_anynz : forall k X n, n + Z.of_nat k <= 256 ->
  detect_loop2 k X n = if anynz X n k then Some Z_TEXT else None.
Proof using .
  induction k as [|k IH]; intros X n Hn; [reflexivity|].
  cbn [detect_loop2 anynz]. unfold Freq, tree_fc, LITERALS.
  replace (n <? 256) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (arr_get (ds_dyn_ltree_fc X) n =? 0); cbn [negb orb]; [|reflexivity].
  apply IH. lia.
Qed.

Lemma detect_loop1_binary : forall k X n bm r, detect_loop1 k X n bm = Some r -> r = Z_BINARY.
Proof using .
  induction k as [|k IH]; intros X n bm r H; cbn [detect_loop1] in H; [discriminate|].
  destruct (n <=? 31); [|discriminate].
  destruct (negb (Z.land bm 1 =? 0) && negb (Freq X TL n =? 0)); [injection H; intros; subst; reflexivity|].
  exact (IH _ _ _ _ H).
Qed.

(* [comment removed for export] *)
Definition DMASK : Z := 4093624447.

Lemma detect_data_type_eq : forall X,
  detect_data_type X =
    match detect_loop1 32 X 0 DMASK with
    | Some _ => Z_BINARY
    | None => if dt2 X then Z_TEXT else if anynz X 32 224 then Z_TEXT else Z_BINARY
    end.
Proof using .
  intros X. unfold detect_data_type, DMASK, dt2. rewrite detect_loop2_anynz by (cbn; lia).
  destruct (detect_loop1 32 X 0 4093624447) as [r|] eqn:E.
  - rewrite (detect_loop1_binary _ _ _ _ _ E). reflexivity.
  - unfold Freq, tree_fc. destruct (anynz X 32 224); reflexivity.
Qed.

Lemma land1_mod2 : forall a, Z.land a 1 = a mod 2.
Proof using . intros a. change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma shiftr1_div2 : forall a, Z.shiftr a 1 = a / 2.
Proof using . intros a. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma szwrap32_u64_is2 : forall dt, - 2 ^ 31 <= dt < 2 ^ 31 -> (szwrap 32 (dt mod 2 ^ 32) mod 2 ^ 64 = 2 <-> dt = 2).
Proof using .
  intros dt Hdt. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 31) with 2147483648 in Hdt.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  split; intros H; Z.to_euclidean_division_equations; lia.
Qed.

(* [comment removed for export] *)
Definition DR (R : bvmap 5 word) : Prop :=
  getr R 10 = zw (p_strm p) /\ getr R 11 = zw (Z.lxor (S + 212) (-1)).
Definition DRP : list (Z * expr) := KPN ++ [(10, EVar 45); (11, EXor (EAdd (EVar 32) (ELit 212)) (ELit (-1)))].

Lemma d0_blk : forall regs m1 m X dt,
  FI m1 m X -> KR regs -> cell s6u_segs m (p_strm p + 88) 4 dt -> - 2 ^ 31 <= dt < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) m s6u_rom)
           (mkst R (if dt =? 2 then ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word)) m s6u_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p)
    /\ (dt = 2 -> DR R /\ getr R 12 = zw (S + 212) /\ getr R 13 = zw (4 * 0) /\ getr R 14 = zw DMASK /\ getr R 15 = zw 128)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X dt HF HK Cdt0 Hdt. open_fi HF. kd HK. open_ubt HUB.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME6u, dsl_SIZE in HaS, HaP, Hasp.
  assert (Cdt : cell s6u_segs m (p_strm p + 88) 4 (dt mod 2 ^ 32)).
  { apply (SymAux.cell_mod s6u_segs m _ 4%nat dt); [exact Cdt0|]. cbn [Z.of_nat Z.mul Pos.mul]. rewrite Z.mod_mod by lia. reflexivity. }
  clear Cdt0.
  assert (Hdt' : 0 <= dt mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
  pose proof (dsl_strm _ _ _ _ _ _ _ _ Hsc) as Cstrm. replace (S + 0) with S in Cstrm by lia.
  assert (MSt : forall x, p_strm p + 88 <= bv_unsigned x < p_strm p + 92 -> m x <> None) by (intros x Hx; apply HGR; apply Hmst; lia).
  remember (dt mod 2 ^ 32) as dt' eqn:Edt'. unfold DMASK.
  destruct (Z.eqb_spec dt 2) as [Cd|Cd].
  - run_open dC 16%nat [false; false; false] [RVal (EVar 45); RVal (EVar 46)] KPN [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; dt'] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (rewrite Edt'; apply (proj2 (szwrap32_u64_is2 dt Hdt)); exact Cd).
    all: match goal with |- ?g => idtac "D0A" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [reg1 HR Hfr|]. split; [intros _; unfold DR; regs_of HR Hfr | fr_weak Hfr].
  - run_open dC 16%nat [false; false; true] [RVal (EVar 45); RVal (EVar 46)] KPN [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; dt'] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (intros Hne2; apply Cd; rewrite Edt' in Hne2; exact (proj1 (szwrap32_u64_is2 dt Hdt) Hne2)).
    all: match goal with |- ?g => idtac "D0B" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [reg1 HR Hfr|]. split; [intros E; exfalso; exact (Cd E) | fr_weak Hfr].
  all: match goal with |- ?g => idtac "D0LEFT" g end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac drd H := destruct H as (Q10 & Q11).
Definition MLP : list (Z * expr) := DRP ++ [(12, EAdd (EVar 32) (ELit 212)); (13, EShl (EVar 46) 2); (14, EVar 47); (15, ELit 128)].

(* [comment removed for export] *)
Lemma mstep : forall regs m1 m X (n bm : Z),
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  0 <= n < 32 -> 0 <= bm < 2 ^ 32 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536 ->
  getr regs 12 = zw (S + 212) -> getr regs 13 = zw (4 * n) -> getr regs 14 = zw bm -> getr regs 15 = zw 128 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) m s6u_rom)
           (mkst R (if negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) then ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word)
                    else if n + 1 =? 32 then ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) = true -> getr R 15 = zw 0)
    /\ (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) = false ->
        getr R 12 = zw (S + 212) /\ getr R 13 = zw (4 * (n + 1)) /\ getr R 14 = zw (bm / 2) /\ getr R 15 = zw 128)
    /\ (forall r : reg, reg_in r [13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_3 ()) [] "#44~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1CQ1Cg005lS1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf4f3f2O:g0073S1E!sI%2spp,4lastf6O4g008:S1Ff7O1g009JS1Gg009eS1Hg00:AS1Ig00:_S1Jp,1pO1O2S1Kg00;eS1LQ!s<'g00<AS1Mg00<^S1N!v2/OQ1NQ!u|%PO2S1QO2S1RO2Q1GQ1HQ1If5O2S1SQ1Lf5!sR$!vU$TO2S1UO2S1V!sP$!sF'MQ1OQ!sD%WO2!sm-g00=<S1X!vE%>NS1Yf8O1f7O3S1ZO2Q1LQ1ZQ!tk&!s%>!ty$[O1!s$3S1\O1S1]O2O2g00?nS1^!x;%@HS1_f<g00AIS1`Q15!t5-1!v$+aO1S1bO1S1cg00AlS1dg00BHS1e!sY$cO2dO3!t'$BkS1fg00CoS1gp,1S!sw1!s+%!sv$hO1S1iO1S1j!tu'kO2S1lO1S1mO3Q!ts$Q1_f=Q!ti,!s\$nQ1dQ!tJ&n!tJ&Q!tE$DLS1o!sO$!{8$pf9O2O1!ss/>Q!u^01!u^/q!s,%r!t,-r!t,,f9!sp1?!sp-1Q1qO1S1sO1S1t!sf-t!sf,!sO$[O1S1uO1S1vO3f:Q!{yJ?f>f=O:Q!{L$DiS1wg00EjS1x!y-41!y17!s;%i!y+1yO1S1z!yB3{!sx71Q!sO5|!tI:1Q1y!sR1O1S1}!u^0!uX/f?f>O;!uQ%G6S1~f?O1!s5%HOS20g00IV!v36O4S21f@f?O3!sT%J^S22f?g00KbS23Q23!sN$Q!}u$24!t}78O1S25!tx-2S26!uN:4O1S27O1S2!s\$9!uR+2:O3!|^%L?S2;!y8$A!x:%f0O1g00LXS2<Q1@O1S2=O3O1S2>Q!sP'fAf1O1Q!s?%!#6C$i201xpB1120O2!}m&M:S2?Q1>!s%$Gg00MTS2@Q1xg00NWS2Ap,2fxfC!zT$<!},11!u=-!s/7!uM%BO1S2C!uM,DO1S2EO!x932FQ1dO3S2GfAg00OXS2HO5Q!tO'0g00PcS2I!v1%QCS2Jg00QaS2Kg00R?S2Lg00R\S2Mf>Q1OO2Q1IO2O1Q2KQ2LQ1XQ1CQ1Yf@O1!xK%!sD$O2S2N!uS=!s5'2D!u#3O1S2O!u%&PQ!tf$!t5$gf?!so$3O1O2Q1TO2!t+4!v\1!v&7Q!t#&RQ2Gn010!s#$20000!s401fAQ2HO5!zi$Q!#:r50O4S2S!sC$Ff0!{f$Q1^Q2IQ2Ng00S<S2T!#4'-1!#4'&t!tO&UO2S2VQ1fQ1IO1O3S2W!yb%!sp3\S2X!tU&!ss4c!ss&YO2Q1mO3S2Z!sO9n!sO&[O2S2\!tD$oQ1pQ1gf@!vs,!#6z&!sh7r!sh&]O2S2^!#7d$T<S2_f?!y&$!#6j,2VQ1vO3S2`!{s%!uN'6Q15O1S2a!uV%g00TYS2b!z@$U`S2cQ2aQ2[Q!s/&]!s/'U!s/&!#7e+9O1S2d!t`$g00V@S2eQ2a!ve%fO3S2gO3O3S2hO2Q2XO3S2i!uI,2f!zZ$jQ1_fEf1O2O3!}|'11r!}|$!v&%!s$$i221RpB0122O2f0Q1wQ1xQ1{Q1|Q!#5{>Af@O;!vi$~fB!y6%20Q21fCfB!w&%22fBQ26Q!#4=%Q!#3i-D!#3i3!#3d-!s}&C!s}/DfC!s}+C!s};E!s}>Q!#4\,Q2@Q1x!#3%'GQ2GfEQ!#3=0!}P'J!~e&2MfB!~|?DO1!tq%!~|+kQ!~>2C!~>3!}]EE!}]-!}F:kQ!}A$!|n6kQ!|i'!|F/!|-2D!|-=!{n$Q2_fC!{i,!{[22aQ!z:+!z1%I!z1/!z+3!z#/~fE!xO/GfF!xO+F!xO;H!xO?!sq+HfG!sq+G!sq;I!sq<!y@>KQ2GfI!y@EF!y@?HO1!to%!y@+l!y@3G!y@UI!y@El!y@<l!y@GH!y@FG!y@NM!y@J!xC%JfI!xC+J!xC;L!xC=!s`%K!s`;M!s`:!x{>OQ2GfM!x{EJ!x{?LO1fK!x{0m!x{3K!x{UM!x{Em!x{<m!x{GL!x{FK!x{NQ!x{K2fM!x2;P!x2:p,3HLbg00V`!#:o$!#:h-O4!u0$!#R[%p,1SO2S2n!s5$gp,1Sg00WbS2oO2S2p!#S>&N!#Bh&s!#BV$qO1S2rO2S2sO2O2S2t!s|/g00XjS2u!#UQ'2v!t-%Q!s:'!tZ&2S2wQ2sO2S2xO2S2y!#H%$Z7S2zQ1HQ2p!sX+O2!s7$w!u$%O2S2{!sS&QS2|p,1FQ!#RP+2C!tE%}!u0$8O1S2~!xQ&!sQ312!#ED6!s2+4O1S30!uk$3!s'$2!#EQ%33!#E^'2S34Q1O!t/A1Q!sX15Q1pO3!sU'!v623!xv%S36O2S37O2S38!}P>TQ2GfR!}PEO!}P?QO1fP!}P/39!}P3P!}PUR!}PD39!}P;39!}PGQ!}PFP!}PNV!}PKtQ38!tj$yQ37!wd>XQ2GfV!wdES!wd?UO1fT!wd0:!wd3T!wdUV!wdE:!wd<:!wdGU!wdFT!wdNZ!wdK!w[$1GQ2{Q36!wd>\Q2GfZ!wdEW!wd?YO1fX!wd0;!wd3X!wdUZ!wdE;!wd<;!wdGY!wdFX!wdN^!wdK{Q36g00[Z!#N<H\f[fJO<!#8?$\_S3<!s^/f\!sU'f[O8!sK%]jS3=Q1x!sB%f[O4!s>%_4S3>f[!#]x&`KS3?!sM'p!sM&Q20!tY-f\!ve&2!sr%Q2o!s7,!#7_3!v&$!#\r'!sg%0!#=<'S3@!#=U+^!#O{?!s$'Q1GQ!ue2]!ue+\!ue$Q!u`%!s=$f\!u9%3>f\!y@%!uV%]!sV&!uV6]!uE+]!uV3]!uV8!u;/_!u;F!}4>aQ2Gf_!}4E\!}4?^O1!u;%!}4+A!}43]!}4U_!}4EA!}4<A!}4G^!}4F]!}4Nc!}4J!ye2_!ye+^!ye/`!ye$_!ye+_!ye/`!sV$_!ye7`!yT+`!ye3`!yeDb!yeG!tq+a!tq$`!tq+`!tq/a!tq$`!tq7a!t`+a!tq3a!tqDc!tqD!{V>eQ2Gfc!{VE`!{V?bO1!u9%!{V+B!{V3a!{VUc!{VEB!{V<B!{VGb!{VFa!{VNg!{VK!yC$c!yC$b!yC+c!yC/d!yC$c!yC7d!y2+d!yC3d!yCDf!yCE!t\%d!t\/e!t\$d!t\7e!tK+e!t\3e!t\Dg!t\B!zw>iQ2Gfg!zwEd!zw?fO1!u7%!zw+C!zw3e!zwUg!zwEC!zw<C!zwGf!zwFe!zwNk!zwK>ff!y-/h!y-$g!y-7h!xu+h!y-3h!y-Dj!y-C!tP+i!tP$h!tP7i!t?+i!tP3i!tPDk!#j?@!zV=mQ2Gfk!zVEh!zV?jO1!u5%!zV+D!zV3i!zVUk!zVED!zV<D!zVGj!zVFi!zVNo!zVK!xz$k!xz$j!xz7l!xi+l!xz3l!xzDn!#p;C!t;1m!t&+m!t;3m!t;Do!#pQXqQ2Gfo!z5El!z5?nO1!u3%!z5+E!z53m!z5Uo!z5EE!z5<E!z5Gn!z5Fm!z5Ns!#j7K!xe/!xT,p!xe3p!xeDr!#pgB2fq!s|3q!s|Ds!#prVuQ2Gfs!yaEp!ya?rO1fq!ya0F!ya3q!yaUs!yaEF!ya<F!yaGr!yaFq!yaNw!#juLs!xN3t!xNDv!#p}Bu!siDw!#q-TyQ2Gfw!y7Et!y7?vO1fu!y70G!y73u!y7Uw!y7EG!y7<G!y7Gv!y7Fu!y7N{!y7Mw!x;Dz!x;:g00aT!#]pHyfxfg!#]p&b[S3HQ1!xa$}g00c]S3IQ!s%7g00d<S3J!#nI$KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3Qg00d[S3RfxO1O5Q1GQ!t4'!#nd%2dO2S3SQ3Q!ui+!sN134Q3Kg00f6S3T!sm535Q3Mg00gPS3U!sE%g00hlS3V!uD&!s|&!x;'!u;$J!vw'Q!$Gc&ioS3W!sf$2O7!w['!t7,zQ2}Q3QQ3Rfy!tQ1zQ!u4=z!u4%Q3T!s\65Q3MQ3U!s@&!t}%z!t}HQ3W!s\$!tx+!}x>~Q2Gf|!}xEy!}x?{O1fz!}x0X!}x3z!}xU|!}xEX!}x<X!}xG{!}xFz!}xMp+01A!#E~J!xU$|!yM,{!xo1}!yM>}!yM,|!s@4!yM'|!yM-}!yML|!yM0!s~+~!t\>~!t\,}!s@4!t\'}!t\-~!t\L}!t\,!{%=p+01CQ2G!wD$!{/E}!{/>p+01@O1f~!{20Y!{23~!{2T!tj,!{5@Y!{5<Y!{5F!u4$!{8F~!{8QE!{8O!u_%!yC<p+01B!yF+!sS$!sF7!yL&!sF,!yO$!sC%!yRJ!sb'!yU'!t0/C!tP0B!tP4C!tP0B!tP1C!tPOB!tP'!z}AG!z}&!$@GD!uz%!{$ADO!z-$!$@P/3Z!{'2!uA%!{-W!$@VD3Z!{-<Z!{-J!$@YE!u8&!{1OI!{1SE!y@0D!y@4F!y@0E!y@1F!y@OE!y@+!t-/G!t-0F!t-1G!t-OF!t-%!zFAK!zF&I!zFHF!zFBH!zF%!$AV/3[!zF6G!zFX!$A\D3[!zF<[!zFJH!zFIG!zFQM!zFSI!xv0H!xv1J!xvOI!xv%g00kNS3\!si&Kp,1S!sr$g00lVS3]fVO6!t1,K!$</+n0S3^Q3]!x=%_Q1p!#HN$oBS3`!s>$!#GZ&10US3a!tp%3]!uS$7g011mS3b!s~&L!tF'KQ3]fW!tA/LQ1gQ3_!yz&p!}<$!t-235S3c!sd'!t-%Q!t%+M!t%'Lg014MS3dfX!t-/MQ1g!#K'&3^Q3d!z=%!t<1d!t<'Q!t7%LQ3d!t7'!vZ'N!t7'Mg015gS3efY!t7/N!t4/e!vU%f!t2-e!t2,!vK$MQ3e!uC3O!t2'NQ3efZ!t,/O!vF$f!u03e!u02N!s|+g017AS3gQ1OQ2rO!$ls$I!sf$S3h!$@t$!s?/2s!{3'!|T'H!sV,ig017iS3jg018ES3k!s|%f1O3pB0000i232Ha!{:$3Q3iQ3j!t0'!s}/!sC$g!$o,&Q!tU+!s4$!tn&W!tU2!ss%!t@%1T!t@,!t:6!sb0123Q1di246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3l!t-$CQ2eg018iS3mO1g019US3nQ!s3&:5S3oQ1Cf!xd$pg01:SS3qQ1C!sE$;1S3rg01;US3s!s;'<@S3tg01<_S3uQ3ug01=?S3vg01=_S3w!{b%>JS3x!s1&mS3yQ1CQ13O2S3zg01?PS3{Q!#=w%!$Cw$!$oq&3|O2S3}O3g01@3S3~Q!sn$!s+'zQ!s_&kO2S40O3S41!s9'OO2S42O3O4g01@ZS43!yd$A:Q!u4&Q3vO2S44g01A\f0f2g01BNS45Q2IQ2TO2S46!#7$$g01Bhf0f2O2Q2TO3dg01CT!t4$If1O3O4S47i284__ff!w8$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xo$;!sr$^!s+$gf0Q3|O2!~P%f0!uS&8!#7[$3!y&$;f0p,1SO1i2<7__arith!s}$<i2=;liafast_de!tI%=!t%+!~8%|O2S49!t-$!#ju$S4:!w$$D3S4!tY$4:!v}$!}l'Rf0!}c&1N!$g,+!s%%!$mL/1S4<!#5G'DQS4=p+01Q!#7l$i2>1z!ue$>f4Q49f0!~x/QQ49!t3&!sj'Q!se%P!#>K%!{&-!zp$Q!zx&Q3pQ!zd&Q3r!xL,tQ!zP$Q3vQ!zF$!yK4!z++2!$K431!$v7$4>O1S4?O1S4@!uY,A!s/'BO2O3Q!zS<!$K9&!sW,C!sW$!zT%Q43O7Q44Q47!yI%!y=%!y4%!y+84B!y+-4C!#8O%!y%3!xv%!xg74BO2S4D!#9A,!sk+S4EO3Q!xk&E!xk0T!xk6s!uG'F!x\+F1S4Gp+01S!wu%!xW&5Q4D!xW1SQ4D!xW'!se&Q!s`%R!xW~!xW%!s%-!$tf,4H!s/'I!x?J!sW+J!x?aI!x?/J!x?UIO2S4K!x?/!sk'S4L!x?,L!x?0V!x?/4@O1S4M!x5+GQS4Np+01U!x53K!x51UQ4K!x5'!se&Q!s`%T!s`&,3HspQ1GQ1Hg01HoS4O!$zN$2S4PQ1H!$z3$2sO2S4QO2S4Rp,4HPBL!#<2$!#gR%2p,3Hcfg01J?!#f|$!$~Z&!#g|1!su%4OO7Q1GQ4RQ1!$UZ'!${G&4!v7$SQ4OO3S4T!sH$2!sw%Q!s=+U!s=$!$XD&4SO2!tz'p!$X@&4V!sG'w!sG0!#VC+!sL$WO2S4XO2S4YO2S4Z!#L=@]!#L=%[!#L=GX!#L=AZ!#L=$Y!#L=-4!#L=6Y!#L=W[!#L=C4!#L=;4!#L=JZ!#L=HY!#L=P_!#L=I4RQ4!tm$4TQ4Y!x&Aa!x&&_!x&H\!x&B^!x&%!$Gp/4\!x&6]!x&X!$GvD4\!x&<\!x&J^!x&I]!x&Q!$H#J!wy%1GQ4UQ4X!x&Ae!x&&c!x&H`!x&Bb!x&%!$DD/4]!x&6a!x&X!$DJD4]!x&<]!x&Jb!x&Ia!x&Q!$DSJ!wy%1GQ4VQ4W!x&Ai!x&&g!x&Hd!x&Bf!x&%!$AO/4^!x&6e!x&X!$AUD4^!x&<^!x&Jf!x&Ie!x&Q!$A^J!wy%!t@+!sc&!%,7%2~!%-i$4_O2Q1f!#@k$!to/!sU11NQ!#HM$`!s]&a!s]&4last!s`B2BO1S4b!s`&c!s`$Q!$n&6!$n#&!$me&!#DC+dO2O1S4e!t6A8O1S4f!t6&g!t64!#EJ1q!t11h!t1%iO3!t-9!%6l%4j!s~%24O1S4k!$nS&!|%Am!|%&k!|%Hh!|%Bj!|%%!$Bz/4l!|%6i!|%X!$C$D4!%#&;4l!|%Jj!|%Ii!|%Q!$C1Gp!#4+$!xR-mQ!{mBnQ!{WEnQ!{A$!zb7nQ!zL$!yr4nQ!yd$!y\-!s_2o!tFFo!tF=o!tF:o!tF1!zz@21!zz&o!zzHl!zzBn!zz%!$Cg/4m!zz6m!zzX!$CmD4!%%%;4m!zzJn!zzIm!zzP23!#7}I!x7-21!y6E22!y6<22!y6922!y62!s]23!sx=3!sx:3!sx/!z-A5!z-%23!z-G20!z-A22!z-$21!z-0n!z-521!z-W!ts&!z-@n!z-<n!z-I22!z-H21!z-Q7!z-V5!xh=6!xh:6!xh0!s[27!s[:7!s[,!yCA9!yC&7!yCH4!yCB6!yC%5!yC0o!yC65!yCX7!yCEo!yC<o!yCJ6!yCI5!yCQ;!yCV9!xK::!xK-!x~2;!#CS,7O1S4p!#BS%q!#BS$!%c~'1S4r!s}2!sb-30O1S4s!sb&t!sb$g01KQQ1lg01KoS4u!vB&S4vO1S4w!z#C=!z#&;!z#H8!z#B:!z#%9!z#0x!z#69!z#X;!z#Ex!z#<x!z#J:!z#I9!z#Q?!#CHI2!xk1=Q!y9$!y'4>Q!xm$4wO3g01L!#}p$!$K-$HUB!sS&CQ2!s?$Q2~!w{%3g01MX!sR5L!%=r'g01Nc!sG9!#bV,g01Oo!sL9g01Q<!sN-RD!st:!%lY+g01SR!u7<!sO+!u<0T`!z0&B!z0%A!z5+^!#h1$V5S4y!sJ2O2!zk0!s=+3!sy$W!{n$A!#M#$Q3j!#m/2g01WnS4z!#l~%!#m9G!#l@$IO2S4{g01XLS4|Q42!#l5AQ3hf0!#vh&?7!#vh%!s7$!%dm$!#~n&M!u$'O2S4}O2Q1LQ4!$Bl$!vu$Y3S4~!sM&!$;%$S50!t^$g01YUS51!w,&!s<%3Q2L!s1&2O2!~T,C!~T,Q2IQ!s\+!sD%D!sD+!#3qAL!#3q%J!}|$S52!#3t8f!#3a8I!wt%H!#3a%S53O1S54O2S55!#3g5H!#3g1S56!#3j6S57!#3m4J!#3mC55!#3m:55!#3mII!to,S58!#3p>H!#3p4S59!#3s>N!#3s4S5:!#:w5!x81E!x8,S5;Q4~!ty&!$9C,S5<!#7V$!yQ,!s7$!yQ%!sB%O2Q56!y?058!sJ&!y5?P!y5&N!y5&=!y53f!#8t7S5>!s\,!wz?2!$R8$S5?!w}+S5@!sF1XO3S5A!x'EM!v0/B!x'?L!x'7C!x'?R!x'7D!x'>!ta%J!{W13S5Eg01Z8S5Fg01ZYS5Gg01[aS5!$;H%2Mg01\gS5Ip+02Og01]kS5J!x}$cQ1C!#90$cQ!$Hm-!s5%1I!s/;!#Nm%!sN<24!siD!s/-J!tD/p+02K!s1,JQ2eQ1CO1O3!s$Ag01^HS5K!s0$_OS5L!w]$O1g01`WS5MO4S5NO3S5Og01a[S5PQ2Tg01bcS5Qg01cUS5R!v{'g01d]S5SQ!$`89!s%~3IQ3QO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O2S5|g01eeS5}Q1IO1O4S5~Q2cQ5GQ!wI$Q5QQ5RQ1Pg01fmS60g01h5Q5SQ!so$6!#O}$S62Q5}Q!#?0$S63O2S64!s8$uO1S65O4S66Q2eQ5GO1O3S67f4Q!#>c&i=S68Q5NQ5|O2Q!s1&!t]&2S69O3S6:eQ!|@,!sG$~O4eS6;Q5F!tz$OQ!t/,!$%B%1gQ1o!zo%!%X`%!tx$<O2S6=Q1pO2S6>!sO$^Q1Cf0Q1uO3S6?!$%>$S6@!$,t+!s%/2cQ3mg01jAS6Ag01jmS6BQ1CQ3JO2S6Cg01kVS6Dg01lBS6EQ1CQ!s<$lkS6F!ui%mTS6GQ1CQ!#JH+6HQ!sm&!tt$IO3S6J!|=$n5S6KO2O2S6L!tL%Q6AQ6CQ6DQ!t,'Q6IO3Q!sM'M!sM'!s/+L!s/4!sJ~!#C:&O3S6N!~vA!#C],naS6O!uD$!s+$!$?E$!uE$Pf5!s;04O2S6Qf3Q!#D5%O4S6RO4f1!sL&!s=&!s\25O2S6Sf5!s\/TO4S6UO4S6VQ!$@L+o?S6W!#E#8!$3QQ!xI&XO3S6YQ3~!sA'TO2S6Z!#EW%S6[Q2<Q3uO1Q!tF9g01ocS6\!tb\y!s+$0O2S6]!s4&17O2S6^O3S6_g020GS6`g020nS6a!sZ,1aO2S6b!u-&2:O2S6cO3S6d!#Gd&!tM@6bQ6`Q6]!u`+eO7S6f!ueBQ!u`c2!uR$g!$722!#rf+!%`j$!#rd/O1O1S6hO2S6iO3S6j!u0$!u]Pg!sS&O7S6k!uZC!sw@4{Q4|Q6^!vV+l!vQw!uZ&]!uZI_!uZ4m!tc+!w`Eg021QS6n!s7$zg0224S6o!ub$2!&A^&3!wL$3S6pO3S6q!x,'pO2S6rO3S6s!|Q-uO!#O#&S6tO8!s$%S6uO8!$<F@i2@4__x!#CG$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$!#8R01!$=2/!~H-v!#C|$6w!$8D%1gf5!$J&$3f3!|N&xO2Q1Hf3!#4@$yO2S6z!sU-Q!zC%{Q23f4!sY$!sV%4f5!#8+$|!#Tj$!#5]$}!s`,7!s`&~f8!sX$Q1gf8f5O2f7!s_$70!u'+Q1of5Q6<O2!v}%71Q1u!#Fl,!s+;12;!s+$@!s+$A!s+$B!s+$Cf0!$<S,!&0x'3PBLp+02Mf2fVfWfgp+01dO:S72!$@:56>!#<r$73eQ2M!s5$QO2S74g022WS75!s9%!#=-=!#:7,!#;c%g023:S76!s1&c!yi+77!#<_&NO2S78O3Q6C!#<3%S79!sm&!s/+!#;A4!sJw!#;vJQ!#:O+!~p<!#9LBQ!#7/E!#4uC!#4HE!#3,'g024LS7:!#5fW6`Q6s!#4XHsQ4|Q!#3c+<O3S7;!#4f+7<!#35'7=!#35B!#3,$!~}%!~u%!~m96wQ6zQ6|Q6}Q7!#W0$HQ1IQ71!#[W$71!{2$O2!|r_Q!|D1O3O6!|H'8Q5NQ64!#Gg'65O2O3S7>!#G_266O4eg0250S7?!#Ga$O2S7@O6O6g025QS7A!sV/!#J&%~Q67O3O4S7BeQ7Bg026XS7C!sB$!t-'NQ!#Q|$PQ!#Qw~!#QwdL!s1,K!#QwJQ5KO3Q!#Qm$MO1Q5MO4S7DO3S7EQ!vB%66Q!vK+!#LY+7FO3S7Gf0O4Q!vx+NQ7DQ7GO4S7HeQ7Hg027fS7I!#W+%!#W%$QQ4_O2S7J!$+i<2QQ4aO2S7K!#}<0S7L!sP6cO2S7MQ4eO3S7N!sG6gO2S7OQ4iO3S7P!sG6jO2S7QQ4kO3S7R!sG6qO2S7SQ4rO3S7T!sG6tO2S7UQ4wO3S7V!sG52YO2S7W!&AA$7X!sG6[O2S7Y!#[R$!zd%6<O2S7Z!uo%[!sY6]O2S7\Q1f!xl$!sN%]!sN6UO2S7^!&A0$7_Q3!ue$`O2S7!w'$bO2S7!vc$dO2S7eO2S7fO2S7!vV$hO2fSQ7IQ7LQ7hfO!s1$NQ7gfK!s1$PQ7ffG!s1$RQ7efF!s1$TQ7dfC!s1$VQ7cfB!s1$XQ7bp+02D!s4$[Q7aQ4;!ty$!#^@%!zE%2S7iO1!s>$^Q1=f0!v4,N!v4$O1O3i2D1bpB012Dg028AS7!#<%$!ss%fQ7iQ7ZQ45!s;%!#dx&!uN$k!$YVd!#Cx$6rQ3z!$X}$6q!$XMGS7l!t_$!#@?$oQ1pf0O2Q1of0!x^&m!$XK&S7nf0p+02O!$XO7!uV$O3eO8Q7Yp+02CO6!vu$]Q7`p+02!w9%_Q3jp!#l7$dO4!s$7!yG,!}I$Q68!#5F%Q!#5F~!#5FeM!s1,L!#5FVN!#5F'oQ5SQ5kO1S7p!#eF27K!v3&!sL&pO1S7q!sL4M!sL,60Q7pQ5}Q4dO1O2S7r!sT4O!sT7h!sT%s!sT4Q!tP1sO1S7t!sL4S!sL1xO1S7u!sL4U!sL+g028^!tM,1k!tM%v!tZ$!#Z^%!s8$w!sk4W!t9,7v!sD4Y!uS-!#{+37\!tu-{!sD4^!sb-5!sD&3j!#hn+!s$/S7xeQ7xeg029fS7yQ7o!#5G%cg02:nS7z!#GD$;NS7{O2S7|g02<VS7}!|O${Q2~Q7pO!zD$7|Q!s=+4`Q7q!s=6bQ7r!s=6fQ7s!s=51OQ7t!sT6pQ7u!s=6sQ7w!sk6cQ7v!s=6nQ62!s=6rQ5{!s=6tQ65O4Q2eQ7|!|1;S7~O3S80eS81Q80Q7IQ1GQ2nQ!$~2$!#Vl3!s%~!s%I\!#X42!s$3S82!sIC!s$AS83O1S84O2S85O2S86!zg$GQ2vQ1L!#5]+!sH%7O2S88!sH&!$ze%IO2S89!$#z%!sM%:O2S8!&T+$GQ!sB+1NQ25O1S8<O2S8=O2S8>!sJ4]O2S8?O2S8@!t5/!#AV&2S8A!wt$!#6s$1OO2S8BO2S8C!t=682O1S8DO2S8EO2S8F!sJ612Q8!~d$S8GO2S8HO2S8I!uY02!uK$J!v-$4!uY&KO2S8L!sv9!s%&!$Q&&4>!w93MO2S8NO2S8O!se$O!sn64?O1S8PO2S8QO2S8R!sG$!tg+K!sP$!#8}&!u1%SO2S8T!vU0+02!t6$UQ1!#8]$!sQ&VO2S8W!sQ3!tf$X!sQ&M!sQ&YO2S8Z!sQ/g02=6S8[Q1CQ3JQ5KQ1IO4S8\O2S8]Q1LQ8\!sc&^O2S8_!vl0!s^&!%2'$!sc,`O2S8a!sc$`!sc&bO2S8c!sc7K!s^,dO2S8e!s^$d!s^&fO2S8g!s^7L!s^,hO2S8i!s^$h!s^&jO2S8k!s^7M!s^,lO2S8m!s^$l!s^&nO2S8o!s^7N!s^,pO2S8q!s^$p!s^&rO2S8s!s^7O!s^,!{Z$u!s^$t!s^&vO2S8w!s^7P!s^,xO2S8y!s^$x!s^&zO2S8{!s^7Q!s^,|O2S8}!s^$|!s^&~O2S90!s^65T!s^+91O2S92Q1LQ9!zN&93O2S94!#HY$95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9!t:$HO2S9IO2S9JO2S9KO2S9LO2S9MQ7IQ2nQ85!#G7$p-0Q!#G:@!#XZ9!#XJ\3z!#ct&9Ng02=RS9O!s[7f3O6S9PO7!#Z5'9N!#dADE4__p!%,6$ES9Q!uV&!wp'f0O2S9Rf1!#b5%If!wo$S!#WY3ES9Tf!%5^$!$]n$6hO2!$w]$9Up!%7P%oO3!#Ht/!vpx9P!#qbI6iO3S9VQ6`!#[x,0!$_e$3S9W!w<+X!vq-!t%AzQ4|!#ht%84O2S9Y!sk+Z!#\]GES9[!wI+f1!vn%f0!vl/\O2Q1Lf!#<B$!wN7]f0Q2n!w::O4S9^Q7IQ88Q9L!{C$vQ8!%&+&9QQ!x5$2x!#fP++01k!sj1S9_!x%+!s%%!t~$!#ed1!#z@'!#e@$MO2S9`!s:1!|u$aQ6CO3S9b!#eW&9c!si&9c!#yE+O3S9d!#d1+!#x|,6Pf4!#x6%3O2S9e!#x]54!sR'Qf4!#xS+O4O4!#dyC!#t>[6]!yx&f!#sU06eO7S9g!#e4d!{f;!~{96O6!#txF!{]-h!{]-!tQh7O6S9i!}TK^O3!t_2j!t_s8O6S9k!t_A!x,%!tT-l!#6_-Z!#gv&!#gsYEi2F4__p!#tB$Fi2G4__p!#tB$G!|m:!#rS&3!~t&3f2!#s2,2f!$^Y%LQ1If!$^c$f6Q1Hf4Q!&`L$Q1Gf8!sj'f4!#3_%!s>%:Q1HQ6~!#3q%m!#3q$5!#3q0!#i4TE!s+$F!s+$Gf0Q2nQ!&aY$2:!%1b&9n!#sA1!#4/'fZfjfkp+01!s'$oO<!#4~0Q7IQ8;Q9K!s/$9Q8:g02>6S9o!vO$Hg02>d!s1+?YO3S9p!#?\%qQ45g02@>g02@dO2S9rO4S9s!sq$>Q9J!sz'=Q9qQ!sC%t!s:$@Q9I!sC'?!sC,u!s:$CQ9H!s/$AQ8B!#6Y11H!#KD'!#y2&!s7&p,5Hlast!#;k~!#;kKzQ6`Q6X!#pI'!#;GN!$M6'!#;9H!#;60!#|C-!#;0&1O!#;06f0Q8A!vZ@O4S9v!wO$FQ9G!wu'E!wu,w!s:$IQ9F!sC'H!sC,x!s:$LQ9E!s/$JQ8K!#D2~!#D296c!#D2/Q!#Cg/!#v8F!$1I$!$3a'PO2O3S9y!wiPS9z!#DG/2:f0O2!#DD+Q23f1!'7`$9{!#?|8|f0Q4Q!';f$k!{I~!{IR!#8#'!vtK9yQ4|Q!#C_'!{IZ!#6p&LQ9{!#CO9f0Q4P!#5g&Hsp!#Bb2}!#5Q%OQ9D!z|'N!z|,~!sC'CQ!s2&RQ9B!sO'Q!sO+:0!{j'AQ!{Y&TQ9@Q7IQ1KQ8S!#4m2R!#V5'p+02K!x8~!x8O4|Q!#}~,!#H|UG!$2r+:1!{{J:2!xF0Lf0!#~#%!#Hn%GO2S:3!{s6:4f0Q1K!vh?!xK&WQ9?!s/$UQ8V!wQ3Lp+02PQ1T!$bW$Pp+02J!wW~!wWR!$@4+:5!wZ-!v}M6!v}5TO2S:7O2Q!vv98!#Q9%!$#r$O2S:9!v8;!w#&ZQ9>!s/$XQ8Y!w#8O!%^i$+02Op+02I!w#~!w#S!$;K-:O1!%P,'!w4X:!w45!'RX$!w19;!w1/O!v?=!w-&_Q9=!s/$]Q8^Q!#Bz&Q9pQ8\O4Q9r!sN&cQ9<!s/$aQ8b!sN1`!sN/gQ9;!s/$eQ8f!sN1d!sN/kQ9:!s/$iQ8j!sN1h!sN/oQ99!s/$mQ8n!sN1l!sN/sQ98!s/$qQ8r!sN1p!sN/wQ97!s/$uQ8v!sN1t!sN/{Q96!s/$yQ8z!sN1x!sN-90Q95!sN$}Q8~!sN1|!sN/4Q3j!s/$2Q93!sN091!sN'!#{+8S:<!s=7!sE,=O!#{P&!#fG+AJS:>!#{R%R!#{R~!#{ReN!s1,M!#{RVO!#{R&:?Q5kO2S:@!#=Y$:@Q84!#MX%!#cj+:>Q:?Q5lO2S:A!sO&A!sO>mO2S:B!sO&B!sO>nO2S:C!sO&CQ8<!sO;oO2S:D!sO&DQ!'\A$!sO7pO2S:E!sO&!$gk$!sO9qO2S:F!sO&FQ8D!sO;rO2S:G!sO&G!#<M$!sO8sO2S:H!sO&H!ul>tO2S:I!sO&IQ8M!sO;uO2S:J!sO&J!sO>vO2S:K!sO&KQ8P!sO;wO2S:L!sO&L!uC>xO2S:M!sO&M!sO>yO2S:N!sO&N!sO>zO2S:O!sO&O!sO=3IQ5zO1S:PO2S:Q!sW&Q!sW@:PO1S:RO2S:S!sW&S!sWARO1S:TO2S:U!sW&U!sWATO1S:VO2S:W!sW&W!sWAVO1S:XO2S:Y!sW&Y!sWAXO1S:ZO2S:[!sW&[!sWAZO1S:\O2S:]!sW&]!sWA\O1S:^O2S:_!sW&_!sWA^O1S:`O2S:a!sW&a!sWA`O1S:bO2S:c!sW&c!sW'!$'^:!s$AS:deQ:deg02BNS:eQ:?Q2cQ7zg02CWS:fQ1CO2S:gQ7}Q!s4$Q5kQ84O4S:hQ2cQ!s@0l!s@&i!s@4m!s@&j!s@4nQ8<O4S:k!s@4oQ1]O4S:l!s@4pQ1OO4S:m!s@4qQ8DO4S:n!s@4rQ8GO4S:o!s@4s!tj&p!s@4tQ8MO4S:q!s@4u!s@&r!s@4vQ8PO4S:s!s@4w!tP&t!s@4x!s@&u!s@4y!s@&v!s@4z!s@&w!s@3:P!s@&x!s@4R!s@&y!s@4T!s@&z!s@4V!s@&{!s@4X!s@&|!s@4Z!s@&}!s@4\!s@&~!s@4^!s@%;0!s@4`!s@&1!s@4b!s@&2Q2eQ:gO1S;!#=<A!s$9S;4O2S;5eQ;5Q7IQ1!#u,+!#=h%QQ3Jf0O3S;6!}/%;6!#;l%S;7pB112!#zU$!s_7!$#g$!sd%8!sd&8!sd+9!sd%S;:!sg<K!sb%;!sb&;!sb+<!sb'=!sb<L!sb%>!sb&>!sb+?!sb'@!sb<M!sb%!#?y%;A!sb+B!sb'C!sb<N!sb%!#?:%;D!#;{%S;E!sb'F!#}F$;GO2S;HO2S;IO2S;JO2!$8v$D6S;K!%+@%Q!v^$2Q;7epB0120Q7IQ;:Q;JQ1CQ;K!%}0$!sM,9!sM/=Q;I!sM'G!sM0<!sM/@Q;H!sM%g02ENS;L!sR0?!sR/CQ;G!sy'N!sM0B!sM/F!$FV$g02FlS;Mf0O1Q;E!sH'!#H'0!vh2g02HGS;!$RL&T!#GX~!#GXeP!s1,O!#GXVQ!#GX&;O!|x+P!yR&P!z6&!|u9;NQ;O!|s1!#@c%;Q!s_G!|k&R!sZ&R!sZG!|c&!#AB%;S!sZG!|[&!&6Q%;T!sZG!|S&!#Ay%;U!|S&!sZ&!#>00S;VeQ;Veg02ILS;W!yO&S!yO~!yOgO!s1,N!yOWP!yO+XQ!#8m13JQ1]!$B_$!s=0!$7w%!sB8K!s=9L!s=9M!s=9NQ8PO4Q!#:&0S;YO2S;ZeS;[Q;ZQ1dg02JUS;!&@X%2RQ;!|I$7zg02K^S;]Q2IO2S;^O1S;_O4S;`eS;aQ;`g02LdS;bp,2fxQ1xg02N0S;cQ5_Q2cQ2IQ2T!s/-eQ2I!$%P%;d!w'$?Q7{O1O1S;eQ7~Q;4Q;_p+0!'pP$!y>~!y>]Q!s1,P!y>KS;fQ5K!y?&R!y?$Q2F!%92%SQ2Hg02O@S;gQ5}Q2QO1S;hQ2cQ7{Q5S!y;%!s4,!yL%O1S;i!s<&7t!sE-LO1S;j!s7-MO1S;k!s7-NO1S;l!s7-OO1S;m!s7-PO1S;n!t+'p!s/'q!s/'u!s/'w!s/'v!s/&63!s/%g02PIQ5!&e0,S;o!sJ'5!t9'|!tB,5\!u[/5]!s40^!s4+7r!s/'s!sF-a!sT0b!s40c!s40d!s40e!s40f!s40g!s40h!s40i!s40jO1!|=${!xwCS;p!sGA!sK%qQ2eg02QQS;rO1Q:PQ!~6%!#LV'!#LE'!#L4'!#K{'!#Kj'!#KY'!#KH'!#K7'!#J~'!#Jm'!#J\'!#JK'!#J:'!#J%'!#Ip'!#I_'!#IN'!#I='!#I+'!#Hs'!#Hb'!#HQ'!#H@'!#H/'!#Gv';2!s/&!#68-8G!#68<!sB8K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=85T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=%!#P&X!s$cS;sQ2eQ;]!#4]%zQ;]Q;]O2O1S;t!sA2!s%&{!#Yl$;uQ:fO2S;vQ7{O2S;wO1S;xO9S;yQ7GQ45!#>k$RWS;zQ3n!$rl$2S;{Q7}Q!s9,Q!sU$O4S;|O2Q1^Q;{g02S`S;}Q1xQ!#>v%TQ;dQ;eg02TaS;~Q2F!#>Y$g02UmS<0Q1CQ;fO2S<1Q;_O5S<2Q!$t0&8Q;|O3dQ46g02VMS<3Q16!%Mj$6f1!%Mq'16f2O1f1f0O!%Yu'2VkS<!+IP$2Q!s/$1O2O3S<5!$m<&^Q1CQ<4!+0^$!s/%0O2!sh&6f3O1!sA$!#t&%S<6Q<5!sB&4O1!t$$!sB&g02WUf2!tO%f0n20!%P-&12!s-%0i2H2b!$;j$Hi2I2b!$Kw$Ii2J1n!s1$JS<7Q!uW4<6pB112H!s+$I!s+$JS<8f0Q1<Q2GQ1fQ2FO1S<9!$ol%2F!wR%!uR$!sK%!uT$Q1<Q<9O2O3dO4i2K1HpB212KS<:!+Lo$!u4$L!%S#-g02X9S<;!#Ii%V!#Ii~!#IieR!s1,Q!#IiVS!#Ii&<<g02Y>S<=Q;yO1S<>!yo%GQ!+8I&Q!+8D$2ZBS<?g02[JQ7~g02\RO2S<@Q<>O2O!+7a%<A!$im%!%Se'X!zI'B!#zu,1!w7%]US<C!#I0%TQ<<Q;yO4!%WP4V!#ED%T!%WP$<D!%WP,!$jz$!u;$^YS<E!u;&FO2O1g02_[S<GQ<<!se$g02`bS<H!sJ&IO!%vt&!#Oc$!zW$2!%yM1!y#+W!y#~!y#gS!s1,R!y#WT!y#+JQ!xr0!xA5Y!xA'K!xA2Q!x<+UQ<J!x<:W!x<&U!x<&L!x<5JQ!x/%Q<GQ<J!sv&!wu9!%]z@X!t:&!'vH$S<M!%]z-R!s@,O!%]^7!%]D$!%]6F!'vFE!{#%!%]34<N!#7I%!%]37!'vO5S<O!#WU'<PO!%v4/!zq1Y!zq~!zqgU!s1,T!#QEK<Q!zt/V!zt+R!ztC[!zt'S!zt<WQ<R!zt:Y!y`&W!y`&T!zt5R!zt/R!sv&!zt3!wg0Z!wg~!wggV!s1,U!#3ZVW!wd+UQ<>f1!wd51_!#@:$S<V!wm&\!s5%WO3S<X!wp<XQ<U!wp:Z!wp&X!wp&Y!wp+1!wp'U!wp/U!sv&!wp1!#3^@\!t2&!'~B$S<Z!#3^3Z!#3^gY!#3^H!'~C5S<[!#3^>!'~I5S<\!#3^+]!#3^+S<^f0!zr,\!zr~!zrgX!s1,W!zrWY!zr+_Q<>f3!zr86!zc%`!vl&_!s5%aO3S<b!zr<[!v`&]!v`~!v`gY!s1,X!v`WZ!v`+c!}Y:!&c\%2!&ag$S<d!|M+4!}Y'c!}Y/c!sS%!}Y3!w^57!wO%e!w^&`!s5%fO3S<g!w^<\!w^&^!w^~!w^gZ!s1,Y!w^W[!w^+h!w^:^!w^&\!w^&i!w^+5!w^'h!w^/h!sS%!w^0!#67@`!t0&^!t0&j!#673^!#67g]!#67H\!#676k!#67>b!yi%l!#6:2m!#6:+n!#6:-of0!zc39!si%pQ<lO3S<q!zW<_!zW&a!zW~!zWg]!s1,\!zWW^!zW+r!zW:!&ji%2!&ht$S<s!yM+8!zW'r!zW/r!sS%!zW1!vy/`!vy&b!vy~!vyg^!s1,]!vyW_!vy+t!vy:b!vy&`!vy&u!vy+9!vy't!vy/t!sS%!vy-!~PAd!t-&b!t-&v!~P4b!~Pha!~PI`!~P7w!~P?f!}e%x!~P3y!~P,z!~P/{f0!y~,b!y~&d!y~~!y~g`!s1,_!y~Wa!y~+|!y~:!&p`%2!&nk$S<}!xv+<!y~&!vH%e!vH~!vHga!s1,`!vHWb!vH+~!|e/~!v:%!|e0!va3f!va&d!va%=0!va+=!{G$QO1S=1!sH,O3S=2f!'>L$0!su&!s[3!w>+f!w>~!w>gb!s1,a!w>Wc!w>'=3Q;h!w>'=3!vM&eQ;rO1O3S=4!wF<g!wF&e!wF&!&N=+>Q!w>%!s@%!#30&ef0O1Q=2Q<7Q!#i<'RQ=1!#i4&Q!#i42R!#i4'=1!#i4%!#i/%=6!#?#&`!sP$Q!,/,&<!sm$dO3Q=!u5$7!%\-%=1Q1=!u:5!&us%2!&s~$S=8!u:+@!%YQ$!&t?&!yL$DS=9f1Q2Rf0O6!ss5h!ss&f!ss&:!ss+?!#8&%!s@%O3g02aeS=;!#8w=j!ss&h!ss&<!#8w3h!#8wgg!#8w-S==O1S=>!#8}:!'Js$O1S=?!#9$-=@!#9$>l!#Sc5=A!#8}'=B!#8}&f@Q7I!}O'!wP-!uf&!&xj-!,$d5@O4S=!$:N$Ff@!u}&?!#E>+A!%cm$=D!ux$!,$F$=E!td%S=F!vN,!sX/YO2S=G!%ek$=H!sD3[O2S=I!vp3!&yU3S=J!s`3]O2S=K!vw,!&yb+S=L!sP&=D!%eg$=MO2S=NO2S=OO2S=P!u&'Q!w601_fBf1O2S=R!w?&!&z05S=SO2S=TO2S=!v+$VO2S=Wf0Q7IQ=CQ=VQ!%kS,f@!%kP$=X!%kP,S=Y!uD0@!%kP$=Z!%kP1=[!sM3cO2S=\!%kM$=]!sD3gO2S=^!%kJ$=_!sA0jO2S=`!%kD$=!t;$bO2S=!sv$d!%gG&!ui$i!u#&e!s9$^!%gB&!u2'!}|'ffkQ=Xf8Q4_Q!'KR%bQ4!$:G$!,'M1fO3O3S=g!zl'h!%ds$=[Q=c!tI3!ti$i!tI3!v1+!tL'jfgQ=Zf8Q4a!tL-aQ!t3,k!t3&]Q=b!t33!ul$l!t3/4e!t&,mfcQ=\f8Q4c!t&-c!t&-n!t&&_Q=a!t&3!wJ$o!t&0i!t&,pf_Q=^f8Q4g!t&-g!t&-qO6!sy3!x&$r!sy0k!sy,sf^Q=`f8Q4j!sy-j!sy-tO6!$KU'=Ce!z]$!~>%=U!zj3qO2S=u!%q;$=v!sA0tO2S=w!%q5$=x!ts3!s_$y!ts0r!ts,zf[Q=uf8Q4q!ts-q!ts-{!un5!t?$|!sy0w!sy,}fZQ=wf8Q4t!sy-t!sy-~O6O4!ua&!ul$=FQ=TQ5?g02b?S>0!&O[&IQ2Ip-0f0g02b[S>1Q3jn0112D!&Pr&i2L1!$OG$LQ1dQ2Tf0O6Q>1g02c8S>2!#3G,!#5z$>3!#5z+f0O2i2M2H!&Zq$M!'YI$S>4!tb$QQ=SQ5A!s2$HQ=O!u|0jQ!,7C$!{u-m!uy+>5p+02]Q=Gf9Q2Y!u|,2Y!u|,>6!zk&JQ=Ng02cWS>7Q1=Q!#6t$!#C4'j!#C4~!#C4ef!s1,e!#C4Vg!#C4&>8g02d5S>9Q;qQ2[!vF$1!wt$!&I'&f!&4M+O1S>:f=Q2[O1S>;Q45Q1=Q>:O2!&%v%!vg$>:!'L4%=!sn0g!&5=,><O1S>=!x90!#;;0h!#;;2!xU%Q!%vr1><Q==Q!%v^gsQ3~!%vd+6Y!'P,IS>!&L%+Q1gQ7m!uY$!uC&6v!#;x%!sP$?!#D2$i!%v]0O8!vZ&>=Q=>O3e!|H&[O2S>@f0O6i2N1A!sS$N!z|$LQ=MQ!zw&!%s3&>8Q!x3&]!x3,!#>K'!,#o'!$GW$>A!x;%Bf=Q2]O1S>C!x;'B!x;/KQ>B!x;/!#C<&!sf'D!x02!sF%g!#?c'!w{&!t%%=?!#H^%=Q>DQ=?!u`,]O2S>Ef0O6!u[&!~T2U!~T2v!~T,Fp+02ZQ=Df9Q2U!~T-U!~T-G!#8B&i2O2_H!sb$O!#@{$f:f1g02e9S>Hf1Q=gQ2hQ46f0O5O2i2P2Hr!sU$P!s+$1S>I!$~A'>J!sy%Q3Hms!u/$Q!#Jl$i2R4__rc!s4$!,@~$Qi2S4Hinv!s4$Sf1f0O2n211100001012!s/$0!#P\$Ki2T3Hf!tH%T!sSEU2H!t5%U!sRC!s+$2!sL'0!sL-!$8l$!u%$Li2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!ut%Yi2Z4Hsc!{C%Zi2[4Hsc!sy%[i2\2E!$9S$\f0O1Q2;Q5EO1!&V5+!&X=/XQ5QQ64Q65O4S>K!$<s'3S>LQ!&Vk-!sB,!&Vk%!&VH$2;Q6?O!$:v$>S>M!%3_/1!%YU<76!s+$7!&Tu%F!sx$H!%YJ$>N!%YJ&>O!s^&!s/]!%Z$+!#7J/!&?<Kg02fDS>P!#5$76[O6S>Q!%XcC!&?]~!&?]5!%7]RiQ!%;1/!uc;tO6S>R!%V9+!&?0Z!s+$E!y:66wQ>!+Ey%S>S!&?E1f:Q1U!#Vg'!&IH$6!#;1-TQ1uO3!sh+!s+J!%UU<C!s+$Ef0Q8X!#?w'p!&I`Bp+02G!%UC0Q2;Q73O1eQ74Q!&IIG!|45!%bX$!%Lt$>U!&I-,>V!s['!&^`4!s[%LO2S>W!&^k+>X!|,'!s/+V!s/4!sJ~!}J;!}Z]Q!}9~!}9~!}9/N!}9$S>Y!sg+!&I'+O8S>Z!&I,j!|f3!&?x$HQ1IQ>!$mf%>T!&I0J!|QD!&S&N!|H%;!|H/O3O6!|L$>O1!&IM2>KO4eQ!&I=$Q!&I89>LO3O4S>[eQ>[Q!&I3$!&F<'>KQ7FO3S>\!&F%5>\O4S>]eQ>]Q!&/]'86Q9MQ!%nG7!%mr3!#;IE8!s/&>W!~-$!~0+^!|9'^!|9/S>_!%m_8!%m9&2!%m9+f5Q!%mg&U!%mCD!#8>9!%igF!&da$8O2S>`Q6X!&A#%!%MX&O6S>a!{xC!%mj~iQ!%l}^kQ!%l&t9O6S>bQ!%kU/!t#h:O6S>c!w{A>`!%R?0>d!%m'9!#=rcB012F!s+$Gi2]4__p!&bA$]!|-?!#=p&f3!#MX+!''G$!#>T+e!%m_%6{Q6xO2Q6y!#4b$1If3O2S>f!%m=&f5!%m621g!&b0$!s>-<!s>&9!&b#$>g!%mX$>h!sE%>Q1Lf9!',3&1Lf7!%{f$>i!#?Ip!s+$!%m~%!s+$]f0Q:9!%n/%!%mz%+02P!%n#75!%n%2p+02JO@!#6G/4Q!%Lw%!%<R%Q!%3g%!$y6$;aQ;`Q!$xR+Q!$xM8XQ!$xM'S>jO3S>kQ!$xC3!$u~BQ!$uy%FO1S>lQ;q!#tc&Q:PQ!$cf,!$cV,;xO9S>mQ>\Q45Q!$bp3!s@$O4S>n!#DM$;{Q!$bk1!tv%!$bB/>n!$bB$Q!$^I<Q<;Q<<Q<=Q>mO1S>o!$[X7Q<?Q<@Q>oO!$[D'>pQ!$[,3Q!$[$0>m!$#C'!$Zf7Q<E!tD&q!#|J'!$Z\$Q<H!s@&rO!$ZWH<JQ!u20>pQ!$WYB!tm/!$W?7!te-!$W?%!t]:!$/|5!$V}0!y/$!$V}'!$Tx:<R!u:5!$QwA!u:/!$Q]7!u:-!$Q]%!u:4!tL'UQ>o!$Nv,>pQ!$NSB!tL/!$N97!tL-!$N9%!tL2!vX7Z!vX4!$Mw'!$Kr/>s!$Kr$<_Q>o!$I3,>pQ!$Hh?<c!u/0!$Eg7!u/-!$Eg%!u/3!t:,!$ED><h!t:0!$BC7!t:-!$BC%!t:0!vA7j!vA4!$B%'!$?y/>t!$?y$>pQ!$?b?<r!tu0!$<a7!tu-!$<a%!tu1!$<a0<t!sx0!$9`7!sx-!$9`%!sx-!um7v!um4!$9F'!$7>/>u!$7>0<|!t[0!$4=4<~!t[/!$1V%!t[0!#~6$!$0_-<9p!$14->v!$14D=3Q>l!t5$!$-82!$,v/!t$%!$,v6>vQ<:!#ox&!$,3$F!$,3,F!$,3$<9O3S>w!#d#%<9Q!$+G$G!$+G,!$+,0!$+G,O3Q!$+$4!$'f0!$+$,O3Q!$%XF!$-D,O3Q=Wf0Q!#cv$pB!#co+!s+$!#cg%!s+$S!#b^GT!sLH!#cRi!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sp$\f0O1n10212D12101021112L1112J!sN$D!s+$1!{M6!'N;:Q!$k~$4O2S>xQ2PQ!'M6X>!'Y};>!'Y}%!'L/'!'K^6ei2^2E!&hI$^!#eS';O1Q4~!'O{/!+^N$2GO3S>yQ1I!'K_-!s7%3Q2L!s1&2O2Q53Q!'K_-!sr/J!sr%IO3Q!'R&9!'KY4!'Qe'!'Q63L!#HI02S>z!'L+7>{!v~5!'L:E!tE&!w&9!sD'!w-$!'K2&!'Ja@!u~-K!u~%J!u~&S>|!'Op+!,vk,S>}!'Op1!s7%!w7%}!#Ic&>z!w705B!'OpET!~+&!,nb3!'OQ$!,m;>!$7]LQ!$IVH!,lzMp+02!,l}H!'Nx0N!#Nd1S>~!#mE&!#ZG&QQ;XO3S?0!#n&+5|!'F%'4S?1Q!#nI,g02fh!'Gb$Q7wO2S?2!s4&62O2S?3O4S?4!sX%g02gZ!&hq%!sD%5Q1kQ3Kg02hbQ3JQ61O2S?6O4S?7Q!'Hn1?6!tS/8Q67O3S?9O3S?:O3S?;f8!,/f&CQ68Q;X!'H9';X!'H9,?<O3!#]0/QQ;XQ?1O4eS?=!v+&?0Q?4Q?:!#pF%23Q23Q1!x6-S?>Q1lO2S??!v|$HQ2M!#}b%P!&rY$?@Q1QO2f0!wS&>S?A!su&!sN%O!sN&B!sg%f0Q??!sR,C!#]2D!#hJDQO2S?DO3S?E!&L=0!%Ec%2S?F!#]^/?G!sy&?G!#]^/?H!#]^>!'EV,6O2S?If6!'EV,?J!s51K!#^4/!sw'9ef6!sv'S!&Li2S?L!'2gd!#^qW!#^k$9O2S?MQ3~Q4{!#^f+?N!#[UY!&;RE?M!#[7&?OQ9kO7S?P!#_ZC!&Og^!u`&4O2S?QO3S?R!&=%,!sB%qO2S?SQ6cO3S?T!$+/&!t,@?S!'B[/O7S?U!u=C!v<C4|Q?Q!v<+V!wJZ>b!u0G!&Mc+?WO7S?X!t<[!#`tA!w4%!&=x,S?Y!#bJp;O6S?Z!#gGM2!#5@'[Q6i!&R@2?\!&:ZJ6q!y_,!s+%7;!#hE%!t=$?[Q40O3!$2p'S?]!#c[0!#c]Zi2_4__x6!s4$_!s+$!#ck/!s+$!#cc@CQ6w!#9H$f6!#C0$!#c\'?^Q!#q;&f7O2S?_f8O2S?`!'F%,!#c@$3f6!'G:$?aO2Q1Hf6!sW%bO2S?c!#d7%6O2S?d!#cf&f8!#cw%S?e!#c[%!sx$:f8!#d:'S?fQ1Gf@!sA&8!#d=$?g!#dY'HQ1of8!#9[%hQ23Q?>!#dg$1k!#>c$S?!#dCP!#?N&!#dI@_!s+$!#dO8!#dL&Q1!'rO&!#A'$S?j!s-&kQ?j!#t-,!#t&+!#d~%Qf2f:f>fZfkflp+01lp+020OB!y%$!#}T&1HQ?BQ??O2S?leQ2MQ?B!'H5$?mQ75!s4%!$-v;!#<G+!#}64!$-t&!#<E$n!#}9+?oQ!#|@:!sA+!sJ~!sJ/!']/'?!%W_AS?q!#=n=?J!#=@/6Q!'\n7!#=L,!#=}/rO4S?sO4S?t!#=Rd!#<YD!#;eE!$#5~!$#56!#><\!'95+!#6YB!&Jl0S?u!#rok!#60&!#5m:?^Q!#5C04!#5C$5!#5C%v!#5C$5!#5C$wO2S?x!#rg&~Q?aO2Q!#5Y$yQ?d!s?&>gf:!#4i%gf:f7O2f9!|k%z!#6l'Q1of7!#5+%{!#sO$?{!$%3P!#4vOf0Q!#4C2!$%K3!#4C+[!#r3$hO>S?|!#4A-!$%M$MQ4v!#46%}g02ijS?~Q1l!$H0G!#>EQNQ!&rl/!zK]41!zKH41!zK2!z<CS@!&I;%Q9RQ!&s2$!xQ+gf1!+}}$@!'Ph%@!'Ph3!sh$2!+rr$!#8Q$!'PE02S@3O6!z,$8Q;XQ?3!#Os'?!#;D$@4!#Ol34O4S@5e!#Ol,7Q?9g02k5S@6!sQ+1lQ4<!#Wj%P!#Wj$O!+s{,?BO2!u5$fu!xH_!$2w-!xS<!#CW@!&V6,4<!&V6'!wbG7!wb,:!,?~%9S!&V+$!sp$!wO28!$N<$Qp+02K!wP1!$;</!u|3!#92%Pf1!#92+!$PbH!+z01!$Pk$?[Q6pO3O3S@9Q40O3S@:!+z]+41!$Q:+?[!#EJ,!#5}FS@!#Tj$!$QE,!'dF$of1!'KM$!xb%Q1gQ48!'ID%!#Z0$3!#3t-S@<!vJ',1S!zs2:Q2?Q3n!-r0$@=Q@=!#[q&?Q@=O1S@>g02lKS@?!zK&RQ!$U^%!z9&@O2S@@!|K&AO1Q3KO4g02mKS@BQ@=f0O2S@CO!%^~+mmS@Df0O1!#~?%QQ3J!{?%3O3O2i2`2bs!uz$`O2eQ2?Q!tg/@>Q!tZ468Q;OQ?5O2S@E!tY&F!tY&Q!tJ,Q!tE&!sU&6O2O3!#XO%!t8$!}R27O4eS@G!}R-8Q67!#CK>!#Xo4?n!#CQ&!#CN&!'dA'!#XQ&@H!s[4!$7d-CO3S@!'y}&S@J!sS&!s/,H!s/4!sJ~!$B6T!#Z\?7O2S@Kf7!#CN,@Lf2Q?IO4f7!#D-87!#D-+!s^0MO4O4S@N!#5<B!#@p@g!#Yk/S@O!#DXd!#6J9?OQ>bO7S@P!#WG_3zQ3~!'sH+S@!$E}D!'xVa1bO2S@RQ6^O3S@!#Yg$!'wxN@R!#Dn+@T!t|C!$=Qf!uhW!'$k$!tz+!sSA@!#\e3@!#\e+!x,F!z/-V!#W3h!#Gy$i2a4__x!,2c$a!#H/>!#9]&f!#p$%@W!s6&7!#W-1@X!#W-+8O2S@Yf9O2S@Z!sf'f6O3S@[!#Hx+9f5O2Q!#W3+!#H0$@\!#HR'Q23f7!#I<$@]!sL%7!s{%^O2S@_!#WY%7O2S@!#Ix,;!#W$$@af<!#I:'<f8O2f;!t0%b!ta&8!u9$!#HzO!#I$Na!#I-=!#t+/R!#C@$QO3S@c!$<U-!+NL'!sH+2S@df6f:f>f?!#I\-!$<_/!#s~&Lp+02P!#<4%O!#u2&@ee!#n[/?6O2Q?<O3S@f!#;238O4S@g!#E^,!+7^6?B!$XT$@hQ!+7,&!#Ws>!#V3'!#W|4?D!#Wn+@i!#9T&i!s_3!s/+!sJw!#WRB!#:a'!#VN~!#VN8u!#SS~!#SS,?xQ!#Rl$?z!#E;+?{!xT&j!+$LH!|?UEQ!#Qa0!#B|&h!+$6$@keQ2M!s5$!{o$lQ75!s4%!z2?!#\H,!ww~!ww97=!ww~!ww<!#Qs&@j!#Qi%j!#W<}Q!#V\5!#3d-!'{k&;X!'{k&@m!#3l266O4eQ!'{f$?0O2S@nO6!s$'!$Xj+!sR$!#|{$?1Q?;O3O4S@oeQ@oQ!'{b1RQ;OO3S@pQ!'x{1?8!s/'!#}n&!#~S&Q?1!$Hp'!~F$S@qO3S@rO3S@s!$ZD0RQ;OQ@sO4S@teQ@tQ!'yB1U!%2o$@u!'yB=U!%1p$@v!%4p1@w!sP6cO2S@x!%4s$@y!sG6gO2S@z!%4v$@{!sG6jO2S@|!%4|$@}!sG6qO2S@~!%/,$A0!sG6tO2SA1!%/3$A2!sG52YO2SA3!%:U$A4!sG6[O2SA5!$,k$!x?%6<O2SA6!uo$A7!sY6]O2SA8!'yB%P!sN%9!sN6UO2SA:!%:Y$A;!&YG$A!t'$=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2fWQ7IQ@wQAD!'yM$@yQAC!'yM$@{QAB!'yM$@}QAAfJQ7IQA0QA@!'yX$A2QA?!'yX$A4QA>p+02H!s4$7QA=!%%\,!'yB&QO2SAE!'yB9R!'yB'!~Y$!%%D3AEQA6!%%D+7lQ!'w8&!,Pa8!sV$!'w8$A5p+02G!%/E$A9QA<p+02!u/%;Q!'w8$E!'w8E!{?$Q!%/o'U!%/o%;f!%,U-R!%,U&AFQ!'tn4!{^$Q68QAFQ!'tf4@x!sD-!'tV3@z!sD-!'tF3@|!sD-!'t>3@~!sD-!'t63A1!sD-!'sg3A3!sD-!'sg3A5!sD,!'sg4A8!sD,!'sg4A:!sb-!'sgCAGeQAGeQ7yQAF!wG%7~O3SAHeSAIQA!'G/$6Q1GQ!'li$!'lH$!'l&$!'kl$!'kC$!'j}$!'hq$!'j9$!'iU-!'i7-!'hs4RO2SAJ!'1g%RQ8GO2SAKO2SAL!sQ3!{U$M!sQ&!&v_$SANO2SAOQ9!}Q$PO2SA!sM$!s}$SO2SATO2SA!~6$VO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^Q!'ao0!'3\'!'^M'23O!'3Q5Q9[Q!'Za0!sN3O4SA_!$k@%A]Q!'ZaH!'[M1SA`!$5aD!'Yg:!s+%T!$k-9!#XV/!+SN&6Q!+SD-O!'YoE!#WY^9iO7SA!$k7~!$k7Ck!$k7^>b!$k7^>cQ!'WK;O!$iFm!s+$!$i>Df4!#TK1Ab!}G$Sf6O2!$v~%!$hh%f6!$ha55!sN$!s>,>Q>hO2Q!$hI~!$hI'!$&x4!/1+$SAc!s-&dQAcp!'W`:=fAf^fnfo!$h\'3!$h\37IQ8;QA\Q!'Vt'A[Q!'Vc'AZQ!'VR'AYQ!'R+'AXQ!'Qs'AW!'I/&LQAV!s/$!'Qb+Q9zQ!'N:/!'kJ2!'Jf,AU!'JI&OQAT!'JU+ASQ!'JD'AR!'JD+AQQ!'JDHO!#5?7:2Q!'G/6!sS2!tl%ALQAP!s/$JQAK!t<3Lp!&;R$!'G/%Tp+02N!tB96Q!'DS0TO2SAe!s\;!tK&O!'DS%AMQAN!tK8S!'DS'Sp+02M!tK9:Q!'Am0S!sY=O4Q!'<~AAfO!'<~1Q:>Q<<!'::$Ag!#N-$Ag!'6R9<<!'::$Ah!sO&h!sO>mO2SAi!sO&i!sO>nO2SA!#OQ%Aj!'::9<<!'::$Ak!sO&kQ!'::8<<!'::$Al!sO&l!'::9<<!'::$A!'c8$QAm!'::9<<!'::$An!sO&nQ!'1Q8<<!'::$Ao!sO&o!ul>tO2SAp!sO&p!'9i9<<!'::$Aq!sO&q!sO>vO2SA!-,F%Ar!'::9<<!'::$As!sO&s!uC>xO2SAt!sO&t!sO>yO2SAu!sO&u!sO>zO2SAv!sO&v!sO=:PO2SAw!sO&w!sO>RO2SAx!sO&x!sO>!}l$!${7%Ay!sO>VO2SAz!sO&z!sO>XO2SA!$/`%A{!sO>ZO2SA|!sO&|!sO>\O2SA!,1J%A}!sO>^O2SA~!sO&~!sO>`O2SB0!sO%B0!sO>bO2SB!$+R%B1!sO'!'9BYB2eQB2eQ:eQ<<Q;4O2SB3eQB3Q!'0b7U!&~h&B4!tO&4!',x&B5pB!'0b<U!&~m/B!'1H%B!'1H'B!'1H%SB8!sg<!&~u$B9!sb&9!sb+:!sb';!sb<!&~}$B<!sb&<!sb+=!sb'>!sb<!'#,$B?!sb&?!sb+@!sb'A!sb<!'#5$B!'Ip%BB!'0b&BC!sb'D!#VA$BEO2SBFO2SBGO2SBHO2Q!'-l$!#k^$U!'-l%B5!'-l,B8QB!'/g%!'0]%!sM+!'1+-B;QB!'/b'G!sM0:!sM/>QBF!sM&!'0X$!sM+=!sM/AQBEQ!'0X-!sM+@!sM/D!$/%%!'0S%BC!'0SGQ!'0N'X!%^3~!%^3eT!s1,SQ!%^3UU!#W\&BI!|d+!'LH%BJ!'-%BBI!|_1!'LX%BK!s_G!|W&!'Lc%BL!sZG!|O&!'Ln%BM!sZG!|G&!'Ly%BN!sZG!|?&!'M+%BO!'0N?BPeQBPeQ;WQ<JQ;YO2SBQeSBRQBQQ7Ig02njSBS!#dz%VQBIQ7}Q;]Q2Ig0302Q!$d}%|O3SBTQ2XO4SBUO4SBVQ!'Y`$!tj%!$33+!#I_$T!$4l%SBW!$P$%SBX!sR$gQBW!-<%%QO2SBY!#tSD!#tD+!$0o$!v5$4uQ17O1O2!#tW$!$0M+BZ!s]&!s/]!%UBA!$aoD!$'-E?[!%@v4SB!$K{~!$K{'!$B~B4|!+;{,B\!t?D!$_dC!$'bWVQ6`Q!$aIO!u'+O7SB]!u,DV!u,}!+~XI!$`0$!u,0^!tc+!wlC6`Q@:!wl+_O!$,im!#X;%!$,[8!#yz%f!,e/13SB`!#uX%>f!$+/+8f6O2Q!$+a+8!~j%a!%B]+23f8!$,/$Bb!sL%8!+}F%B!$]_&8O2SB!$O6&6~f;O!$+z&;f9!+}<&!#48-f8Q1of9!#o:$BeO2SBf!#46%!#Y,O!#v}Of0Q!#Xv'U!#Xn$B!%jx$SBhQBg!$\p7+02Vp,1Sf7f?fCfIf_f`fpp+01mO?!#SK4!$b8A!$pa,!#4SD!#3s~!#3s+!~|E!}?E!$jAD!$iP[?ZQ!+EwMxQ1CQ@9Q3}!$i2$!$QP'SBi!}7vB!$h#Q!}8+?cQ?dQ?eQ!$fN&!+:&$!#<m$f!#<m-j!{v}!s+$!#b1;!{yL_fpfqp+021p+025!$ek0!#GD%!~X'68QBI!$JC$Bk!~O&!um'k!um,O2SBleg0318SBmQBIQBTO2SBne!&&%$g032=!#A<$QBUO3SBog032ZSBp!#A`,g033^!sL0qO4Q!sv&qO2!%/?,101SBreQBVeQ1dO4Q!'GG'VQBIQ2cQ;^QBUQ;_O3SBsO4SBteQBt!%Ma;X!s/,;dO3O3SBuQ2c!'G'&Q@BQ7{!$8]$;eO3SBv!%Mt%Bsp+02YQ<Q!%Mt+V!%Mt1W!%Mt%!'Dg9!'DZ4!'DR'!'DJ'!'DB'!'D:'!'D2`Q!'Cx4?6Q;pO3SBwO3!s$ASBx!%P&2cQ;]QBT!%P$&O3SBy!%P8-2cQ;wQ7}Q;v!t^$}Q;uQ:fQ7}Q7{Q1C!#G>$O4!$Q5$?6O4Q;xO3SBzO9SB{Q@s!%Pp7!s@$O4SB!'4b'!%Pp2BuQBvQ!'4X,Q!'4S$<QO2QBsO5SB}!%Q4,B|!%Q4HUQ<=QB{O1SB~!%Q4>B~!|A$2XO3SC!,rU&2jQ<WO3SC!/7]-!%Kq5B{!%Kq6!%M?'UQ<E!tR%C2O!%Ky1<H!s@&3O!%QBH!#R`$[!#R`~!#R`eW!s1,V!#R`VX!#R`&C4Q!x#0!wb/!$0G$]!&|}%C5!wk<YQC4!wk/!%9i,[!~Y&Y!wC$SC6!x,4C4Q!w},C4!sv&!wu9Q<^!%Sz/c!u3=<aO3SC7!u&<[!sd${!%PY6!yo+c!th-!%PY&!th4!tZ'hQB~!%T0,!tZ+<VQ<fO3SC8!tZ<\!sd${!%Py6!%T>'h!tZ/!%Py%!tZ2Q<o!&xO-`!{&~!{&g\!s1,[!{&W]!{&+9QB~!%VB,!wA,!&xF&!-PH%SC:!wJ<_Q<r!wJ0!%SN+!%VY'r!wJ/!%SN%!wJ3!tQ3!&u9&d!tQ';!tQ<`Q<t!tQ0!%T#+!%Vp't!tQ/!%T#%!tQ0Q<{!%V5$!tQ,pQ<xO3SC<!tH<cQ<~!tH0!%Sl+!%VC'~!tH/!%Sl%!tH1!sx/dQ=3!sx/!%SW,!%VC&=3!sx-!&Z~&!sx-!%FJ5!%RX,0!&W_1Q!%F3_e!%F3Hd!%F3Pj!%F3<SC=O!%a~-!vW+f!}t&h!}t~!}tgd!s1,c!}tWe!}t+>!y>0!%Vz+!&h=0i!v-~!v-ge!s1,d!v-Wf!v-+?!#;V-?p+02g!{}1!%Zu2=!&c[%!%Zu&SC@!%]e2!sS/!vt%>8!&e4,>8!sf&!&e4'CA!t=1!#=i,k!#=i%i!#=i%B!t&+!&e4&!s@%O!%^</C@Q=6Q!&c|B!-Qn%2!-Oy$SCC!t&+!&c|%!-P:&!uU$DSCD!&c|=l!ss&j!ss&E!ss+!&c|&j!u['!&cw?n!sn&l!sn&F!#433l!#43gk!&cw/CGO1SCH!#49:j!&cw&CI!#4<H30!#4<>JO!%a?5!wE/!u`&!-TZ-!&cZ2!&c1-!&bq-!&bg4!-T;3SCK!sV-!&b],!-T>+SCLQ=MO2SC!s'$N!uc'SCO!uf0!&bC'!-TJ5SCPO2SCQO2SCRO2SCSO2SCT!&bC'CS!s/$YQ!&`K1!-T^%=ffoQ=XQ!&_Q<m!-M6$=jfkQ=ZQ!&^m<m!-FW$=mfgQ=\Q!&^:<m!-@c$=pfcQ=^Q!&]_3m!-@k$=sfbQ=`Q!&]+=CR!t0$vQ!&\T1m!-:i$=zf_Q=uQ!&[y3m!-:q$=}f^Q=wQ!&[F7CQQ!&Yn$COQCP!&Yn+C!&N@0n!&Yn$!&YX$aQ=GQ!&Y>&CKQC!&Q@'!&Y90n!#8H~!#8Hej!s1,i!#8HVk!#8H'UQ>9QBx!&Y48j!&Y4/CVQ!&Y,'CV!&Y,0CV!&Y,7k!&Dz,CWO1SCXQ1!&Y,;l!&Y,HCWQCG!$Vg+>>Q!&WB&m!&WB9CXQCHO3eQ!&W8$!sD$N!xq$!&W36!v2,!&W33i!&V;&CYQ!&Vt'CY!&Vt0CY!&Vt4j!s_+Z!uw2!sF%k!&Vt8CIO!&Vt&CZQCI!u:$!&Vj:n!&Vj$!&VT$^Q=DQ!&V:+!s|$OQ!&UW,C[O!%p_~!%p_~!%p_KQ2;Q>~!&TV'?0Q!%e3'!$e5+!$eG'8Q>LO3SC\O3SC]O3SC^Q!%c71C]!$sd%??Q!%bL'?BQ!%b+F!#~>1>UQ!,-f'!#}<+SC!&?w?T!$SA-!%`u:5Q6Q!xQ%`!&IZd!#pED!$ScD!%\2[9kQ?WO7SCa!sgZ>bQ!%Y?/!sdRc!&Tr0!%Y/2!$SD~!$SD0>S!~d$Cf5!${r$Cb!$SJ+C!,En$H!%X4%f7O2SCd!#yd%5O2SCe!$S['7!&<z$CfO2SCg!$Sa-6!,8f,C!&=A-6!&=A'HQ?{!%X4+8!%X4'!#@|'!s+G!$T'XAMQ2nQ9n!%$@$!%W\=!%WZ$20p+02K!%#d1?leQ!%WDP!%le95TO2SCiO!,x9-Cj!s[&!&TL4!sA+!sJ~!sJ/!%:PHSCk!$ywM!#3/f!%V@~!%V@Y!ud;!#|p+?uO8SClO!$,f~!$,f'>S!${~8?_!&GO$1!z7$mO2SCn!~S+Q?!$Te%?h!$|>V!}MI!%TZ_!}C%?SCo!}F/O3O6Q?}Q@3O6Q@4eQ!%O~2C\Q!%Ed1>L!#<U-!v_6!}t8Ci!$;y&I!%E_/Cp!sP3!%F3'!~;%!s:%J!%Ej$Cq!s^+r!|{'!s/+p!s/4!sJ~Q!%Ejp8O2!%x]-f2Q@KO4f8!%EM+!-@q-Cs!$lI5!sR'?If8!$lIP!&WqD!%Eh~OQ>c!#>\D!%E8D!%C\~!%C\+@U!u^[ZQ!&W</!%BR4!#5'gai2b4__x8!s4$!&7X$!#@v&!}gA>eQC!%@K&9!$m91Ct!#@m+:O2SCu!$;9$!$mf$f8O3!%AX,!$<O1;O2O2!sE&@aQ!$<B+!s?%!$<5'1gf=Q6hO2f>!$02&f>f9O2f=!#A1$GfBQ1Lf!-]j'!tL%:!%BFZ!#6xT!%BR$b!#7+$!s+$F!#AM$!%Ba5@cp!%XL$!$nE+@df2!%B=5!#7?$D!#A\/@eeQ@feQ!%AT/!&zG3@hQ!&z6,!#A{G?EQ!&y{+Cv!#4}&!s/\!$K_B!#@b~!#@b~!#@by!#M8<!&zF0R!~vt!~bC!#A+9f>Q!#@y$!%~`%Q1gQ?h!#\:%x!&z6W!}-U!|zB!#A1I!#KN02;Q@kO1eQ!%CpI!#Hw~!#HwB>ZO!#Fp~!#Fp8!#F[-C!$lr%Cx!#F[~!xY$Q!#Ev52;Q@m!&?t4!&u~$!%CUFC^O3O4SCyeQCy!%CU%!%CE'>KQ@rO3SCz!%Bf5CzO4SC{eQC{Q!%5T-A^Q!%1j7!%1=6!w;:_!#DIC?I!#DB-SC|!&$81!%1X%?s!#Cif!#6ef!%17}>bQ9hO7SC}!sg[cQ9jO7SC~!sgZ?ZQ9lO7SD0!sgZ!&9j9<O6SD1Q!&ta?O!$N}yi2c4__p!-W~$c!zsFe!&%H/6~Q?vO2Q?wO2SD2Q!#]{$<QCfO2SD3!&7;-6f7!&7;+D4!&7;'@a!s;+5!#Ci';!&tH,9!&tH$D6!#3zU!#4$O!#9[$!s+$!#^2%!s+$cf0QAe!$P5+!%3$++02T!&tf9!%3/5p+02N!#Cm0O4Q!%+c%!$wz&!$wo%!$j+&Q!$iK'BXQ!$hg,!$hjHI!s/&!,q\'!#_$'9a!#^u%SD7O!#T9'D8!si&!s/+!%r{-D7!sN+!-WK&!s/?!sr/!$i4c!&K[9B[O6SD:!#50~!#50&!$hCf!$g$f!#3a9!%og@cQ6`Q?S!$[`&D;Q>b!#SxD!$fx,!t[n!&Nw%[!t[+<!$h`A[!''`0D=!u0-!$h34O!#GR~!#GR&B`!#Rx+D>!$h2+BaQBcQBd!#Ao%2:f:O2SD?f>!#R_'?g!%mN/:O2!$hO$Q1GQCuQ1Lf:!#lY,!$gd':Q1of;!&&_-!#BbW!#5l[f0Q4QQ!$g[Rfqp+01mp+02P!&EQ1!#wOC!#w%,!#v@D!~bg!#v@f!#uy^!$fs/!sdRcQ!{}1i!{wl!#uyQD>QCcQCdQCeQ!#u1,6{!#u&$D@O2QCw!{e%Q1gf7!#jV$!$d6'!{$p!#tt8!|e$!zo$O2!#t~%!{>$!{5>!$fm%5!{/%!%Ig2BleQBneQ!$d}/!$d\L>kO3O3SDAQ!$dAW>lQ!$b'3!$ap0BzO9SDBQCz!$a87!s@$O4SDCO!$a89!ti%!$`t/DC!$`tMDBO1SDD!$`t>D!%Cc$2XO3SDEQ!$`fBDB!$`fD!tD%!+Tt4H!s@&G!$`fIC4Q!u20DEQ!$]hB!tm-!$]N8!te,!$]N&!t]:Q>s!$]N1!tZ4!$]@A!vI/!$]@7D!+M\3!tZ4!tL'hQDD!$]@,DEQ!$]2B!tL/!$]27D!+JJ3!tL2Q>t!$]2$C9QDD!$ZK,DEQ!$Z4B!tL/!$Z47D!+D?3!tL3!t:,!$YuA!t:/!$Yu7D!+AX3!t:0Q>u!$Yu$DEQ!$YgB!t:/!$Yg7D!+9,3!t:1!$Yg3!sx-!$Yg8!sx,!$Yg&!sx-!$YgC!',A0!$Wh<C>!tX0!$U%4C?!|J/!$RB%!tX0!$Qm4!'0#$!$RB'DH!$RBG!'1%%!$R,2!$Qk/!t$%!$Qk6DHQ<:Q!'0\-!$Q#$!'0\-!$Pe0!$Q#,!$Pe7!$PK0!$Pe,O3Q!$NCF!$R|,O3QCTf0Q!$>{~!$>{~!$>{N!'0\Z!',/6!'0Y$2PQ!'+QZ!sg&!'+R:!sE&!'+SCei2d2E!0R2$d!$AX'|!'o0-!$AX=!'$>'!&~i/DI!#=t'3SDJO3SDKO3SDLf4Q2;Q6:!'\U4?1O4e!tA-4QDK!$B7+1!&~,0L!%4h$DM!&~,1!sW&6=!$B\7!#X6G>W!#X,2?F!#X,'N!$B{4DO!#eO7?Kf2Q?r!&|[3!$Bd$DP!#WJY@OO6SD!#u;~!#u;'!%3}f!#K$<!$Ba]!#UgE!&J%+DRQ?ZO7SDS!t<ZD1!$Cw@!%4wyB!#dpHAb!#V-%!#dZ$;!#dZ%TQ1Gf=Q!$C;%QCuf?O2SDUQ1GfAQCmO2Q!&t5~!&t54!s+$c!'rA$1!/f70N!%lF$MO3SDVQ1]O2SDW!#Ma%!%>n'!/^e$SD!+t$$SDYQDXQDV!$C|5M!$%L%gfh!&tX'Ep+02GOC!w^$!#V2&1HQ6=Q??O2!/=i$=Q1QO2Q75!s1%!$9LD!#3?$!$BE'6DQDN!#cY%!%MC&!s/+!$Bt4!sJ~X!$8\e@L!#r|/7Q!$83/!s+&Q!&V|-!&W;'?I!s=/!$8@G!'2D[4>O2SD[!'2D1!#5ud@!$+2~!$+2~!$+2&!#5{ED!#dd&!$;80!$FW2!$8Tf!#5=/!|a>@W!#d9,\Q@XQ@Z!%MB-4O2Q!&u;+!#cq$!#d8&!&Sd,!s?%?!$7q,:!$7q$!%M/-7O2f!-W}$DUQ1GQ@YQ1Lf8!$Gw$D]!#68$!#dd$Be!$$?$Be!$$?\!#6?Na!#6E-f0QDWQ!#5H$!$7z/!#5U0!#5Q,!'x90!#5S%!%DE0!$H6%!&u_-@0Q!&r9,1lO!&r91!&r6'5N!&r6'5N!&r6%!#CT34!#CT07QDJQ!&r''M!&r'/L!-Ex%!%^c,6=!#hf%fq!tl'7Q!&oV&M!uG%!&oV6@;Q!&lX&Mp!&lX9!&jg:NQ!&lC/DM!#j9&!&jb;!#_1$M!&Vs%LO3!&ji0!t:F68Q7DQ?5!t9D!sO&!&ku<!w<%7!w<0!#HT+!#:kJ!$M6-!$LK+D!'{o&!s/]!#wZA!&i$D!#Frf!#7{D!$IM~!$IM~!$IM'DR!#7s0!#Je:VO6!#842!#86~!#862!#8&'@[Q@\Q@_Q@`Q@b!#6p'f;O2SD_f@O2QCt!#6l~!#6lX!&c4+!#F<'2!#6{%;!#6}2!#tY1!'RM'!#3D$L!#3D%KO!&c9$O1e!'Rp/5N!%Q\$69!'R`1!~O$DI!+0j+!+0n;?1QD!+0n$D`eQD`!+0n2DIQ@qO3SDa!+0n5DaO4SDbeQDb!+0n[!$9hC!$@QD!#RQ~!#RQ+!}qg!$8`D!$8AD!$7z[DRQD1!$7_~!$7_9!s+$!#QeED\!#Qe%!$7D$D3QD4QD5Q1GQD_fBO2Q!$6W~!$6WC!#QP1Q!~:%PO3SDcQ1]!#x0$!&C81!/}S%D!0k^%D!21M$Dc!$7199f=!++u6H!$713!++u>7IQ!%z2'RQ;OQBUO4SDe!%yi/@A!#Fk&Q@@!#{Z+!$%bD!s%%!#>O1!$7e-DNO!$7L+f!#=|&f!sY3?DQ!#^o'SDg!sN'!s/>!sr/!#>pA!#Qh77!$c90M!#_d07QC|!#QDF!#?Q~!#?Q+!$7i~!$7ieD;!$d6G!$7<D!#__\<!#4z0!$6\8!#@DsB!%mdK!#_e$!#@V$!%wy-9!$bP+@^O2!$7'+D?f?!$6y-=!#QD'=!$6y0!#A:$=O2fB!s7%D_fDO!$7&0;Q1of<!$7&o!#6ENa!#6K:!&Kz'R!'r]$!#6R1S!#6R$RO3SDh!#`|%iQ4Q!#6O+Q!#6O%!'V[%DkQD!$YW+QDh!#RS1R!$0$%;f?fEf[f\flfmp+01ip+02!#NX%F!#Ba/!#@/I!#lH,!#kvD!#kZ~!#kZ~!#kZ-!$8BF!#jf^!$8d?!#jf~!#jfP!#j\&D@!#[b&fAQD]O2Q!%x\~!%x\4!s+$cf0QAJQDi!#j0%!{u%!{l@!{f%!%x]$!{f&C!#?C1!#]p'@F!#>c+E!%xO-eQBmQ;OQBTO2!%xD%QBoQ!%x/'!#?]$!%ww%!s1%!%ww1eQDe!%wt2!s\%sO4SDleQDl!$:0GjO3O3SDm!$:02!+FALOO1SD!%v^&!%wS~!%wSA2!tQ'{!s/'!#{x$Q!%wJEDo!$<EEpQDa!$<E8p!#O0%qO!$<E:m!%vW31QBsO5!$<V-q!+HZMDpO1SDr!$<V?rO!$<V+s!+HZCDp!$3o+!+HZ:!tD%t!$3w'!+HZ+!s@%u!$<VI<JQ!u20Ds!+HZC!tm/!+HZ7!te-!+HZ%!t]:Q!+HZBPp!,xYA!w1&T!0W9$Dv!0W9+Dw!sF1!wB$xQ!,w}'!,wT+!$5m/!v7,R!v75!+IWA!v7/!+IW7!v7-!+IW%!v74!tL'UQDr!$>3-s!+IWC!tL/!+IW7!tL-!$Bt%!tL2Q!+IWB!wU$!,pP>!w;%DxQ!,oL'!,n{+!$9t0;Q<_QDr!$?@-s!+J%C!uY/!+J%7!uY-!$B4&u!$?@7s!+J%C!t:/!+J%7!t:-!$Az&!t:/Q!+J%B!vk$^!vkH!,d$&!,cT+!vk0!uG&!+JSA!uG/!+JS7!uG-!$Bu&u!$@M:!$B[$p!$B[6!+JS,!sx-!$B[&u!$@M>!+JS0!v?$b!v?H!,[o&!,[C+!$@z8bQ<|!u,0!+J}7!u,-!$CN&u!$@z3!,U;2OO1SDyp!+K,-Dz!+K,GDn!t=$!+K,?!t$%!+K,6Dz!,Q}/PQDyQ!,Q}%OO!,Q}1P!,Q}'Dy!,Q}/!sM$!+Km'O!+Km,O!+Km$Dy!%Z6'Dy!+Kj%P!+Kj;!x$$!+KjK!sT$h!xVG!,OE'!,Nt+!$Ba6!+L?0!t,$!,Nq-!%i~2DvQ!,N='D{!t9'!,LK&D|Q=SO2SD}O2SD~O2SE0!yk$!%hQ$E!s/%!%hQ,=eQ!,IM<!,3`%!%h^4=iQ!,H];!s\2!%hk,=lQ!,H7;!s\2!%hx,=oQ!,Gi;!s\-!sS&rQ!,GC;!sS,O!%i:8D~Q!%i:1=yQ!,FE;!tJ5|Q!,Ew;!tJ/!%iT-D{QD}QDv!%bx&D!$J{,9QDoQ2U!s]$!%f+$IO1f=Q2UO!,[B$=!s;'O2SE1O6Q=E!%bl+1I!'=44I!%bU,E1!|U'!sR'!sG'eQ>3!%bW+!sU$O!tz$|Q=SQDxQ!,Gk%T!s+$!,Gk$Q3jQ>1!,Gf0!s`$!,Ga$X!,Ga%Q>!#Y@$!tG%_fBQ!3W-'!s>,>@Q!,YA0>EQ=?!#|j%=Q>3Q1v!#?g&f!'tZ&!,H/%Q!,;4'Q>Hf1Q2!,;//!t`$!,;%%O!&h:,!sh$!$LM~!$LM~!$LM9!$KwLX!$KwbX!$Kw@X!$KwH!s/$df!+X+vX!+X+&E2!+X+\E2!u[;E2!+X+F!s/$^!uVKi2e3Hm!{B%ei2f2Ev!s2$fi2g6USTRM!#Z+$gi2h!s6%!%ow$hi2i5UWIN!s5%ii2j4UPB!s4%ji2k3US!s3%ki2l3US!sm%li2m3Q1!,?0$mi2n3Q1!zQ%n!zK7!v[%i2o2K!uW%oi2p3K2!sf%p!{L+0!{L9i2q3K2!s3%q!{yCi2r2K9!s2$r!tZ=!sR's2K!%K\$s!u-?t3Hf!~f%ti2u3HfS!s3$u!sZ+!u/<v3_H!u\%v!sSEw3_H!s3%w!sSC!s+$O!sL=i2x4Hcf'!wt$xi2y5HPBL!s5%yi2z4Hsp!s4%zi2{3BLd!s3${!s+$Ki2|3TD!s9%|!s9'}3T!sL&}!s9%!sX%i2~3BL!,IL$~!sX-}i303T!s?%30i313CpbpB0131i325C594!uB$32!v7D335C5936!sU$3!xCD343C1!sS%4!sSE53C!tW&5!xq>361a!u@$6i373_H!{,$37i382M!y0$38!t9E92M!yO$39!sRCp!yH1!sL?w!sLHO!tlE:3Har!tm$:!sSE;3Hsc!sS$;!sS'!}G721!w|%2Oi3<3HD!w/%<!t-E=4HPB'!sT$=!sTE>3HS!sS%>!x2??3H!{i%3?i3@3HGR!sZ$@i3A2MF!s2$A!t;EB3HAG!sS$B!sSEC3HRC!sS$C!sSED2HB!sR$D!vr=i3E3HF!u<%Ei3F3P15!sZ$Fi3G3P14!s3$Gi3H3P13!s3$Hi3I3P1!zq%Ii3J2Hv!s2$Ji3K3Hbm!s3$Ki3L2Hn!s2$Li3M5Hstr!sA%Mi3N2HD!s2$Ni3O2H!yk$3Oi3P2H!vW%Pi3Q2!sq&!#A?$Ji3R1X!s7$Ri3S1!sB%Si3T2m1!s2$Ti3U4regs!s4$Uo").
Qed.

(* [comment removed for export] *)
Lemma mloop : forall k (n : Z) regs m1 m X bm,
  n + Z.of_nat k = 32 -> (1 <= k)%nat -> 0 <= n ->
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 -> 0 <= bm < 2 ^ 32 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  getr regs 12 = zw (S + 212) -> getr regs 13 = zw (4 * n) -> getr regs 14 = zw bm -> getr regs 15 = zw 128 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) m s6u_rom)
           (mkst R (match detect_loop1 k X n bm with Some _ => ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) | None => ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) end) m s6u_rom)
    /\ KR R /\ DR R
    /\ (forall r, detect_loop1 k X n bm = Some r -> getr R 15 = zw 0)
    /\ (detect_loop1 k X n bm = None -> getr R 12 = zw (S + 212))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  induction k as [|k IH]; intros n regs m1 m X bm Hnk Hk Hn0 HF HK HD Hstrm Hbm Hty P12 P13 P14 P15; [lia|].
  assert (Hbm2 : 0 <= bm / 2 < 2 ^ 32) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  destruct (mstep regs m1 m X n bm HF HK HD Hstrm ltac:(lia) Hbm (Hty n ltac:(lia)) P12 P13 P14 P15)
    as (R1 & Hms1 & HK1 & HD1 & HZ1 & HC1 & Hfr1).
  cbn [detect_loop1]. replace (n <=? 31) with true by (symmetry; apply Z.leb_le; lia).
  unfold Freq, tree_fc. rewrite land1_mod2, shiftr1_div2.
  destruct (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0)) eqn:CC.
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|].
    split; [intros _ _; exact (HZ1 eq_refl)|]. split; [intros; discriminate | fr_weak Hfr1].
  - destruct (HC1 eq_refl) as (Q12 & Q13 & Q14 & Q15).
    destruct k as [|k'].
    + replace (n + 1 =? 32) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [detect_loop1].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|].
      split; [intros; discriminate|]. split; [intros _; exact Q12 | fr_weak Hfr1].
    + replace (n + 1 =? 32) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (n + 1) R1 m1 m X (bm / 2) ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 HD1 Hstrm Hbm2 Hty Q12 Q13 Q14 Q15)
        as (R2 & Hms2 & HK2 & HD2 & HZ2 & HC2 & Hfr2).
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HD2|].
      split; [exact HZ2|]. split; [exact HC2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma probes_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  getr regs 12 = zw (S + 212) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) m s6u_rom)
           (mkst R (if dt2 X then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (dt2 X = false -> getr R 12 = zw (S + 340 + 4 * 0) /\ getr R 13 = zw (224 - 0) /\ getr R 14 = zw (128 + 4 * 0))
    /\ (forall r : reg, reg_in r [12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_3 ()) [] "#0Mgp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005lS1Cp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf2f1f0O:g0073S1D!sI%2spp,4lastf4O4g008:S1Ef5O1g009JS1Fg009eS1Gg00:AS1Hg00:_S1Ip,1pO1O2S1Jg00;eS1KQ!s<'g00<AS1Lg00<^S1M!v#/NQ1MQ!uq%OO2S1PO2S1QO2g005NS1RQ1FQ1GQ1Hf0O2S1SQ1Kf0!sZ$1!sm$1!s%-!vn$TO1!s$,S1UO2O2!sk+g00=<S1VQ1Rg00>NS1Wf6O1f1O3S1XO2Q1KQ1XQ!tq&!s%>!u#$Y!t9/!t?'ZO1S1[O2O2!wf%i201ipB1120g00?nS1\!xG%@HS1]f8g00AIS1^Q15!tF-1!v?+_O1S1`O1S1ag00AlS1bg00BHS1c!sY$aO2dO3!vO$BkS1dg00CoS1ep,1S!sw1!s+%!sv$fO1S1gO1S1h!u-'iO2S1jO1S1kO3f5Q!y]J8f7f6O:Q!y0$DiS1lg00EjS1m!vd41!vg7!s;%g!vb1nO1S1o!vx3p!sx71Q!sO5q!tI:1Q1n!sR1O1S1r!u^0!uX/f8f7O;!uQ%G6S1sf8O1!s5%HOS1tg00IV!v36O4S1uf9f8O3!sT%J^S1v!xY$KbS1wQ1w!sN$Q!{Y%x!t}4!{&/2S1y!uF:4O1S1zO1S1{O1S1|!uJ,}O3!y{%L?S1~Q1\Q1A!x2%f0!}F$LXS20Q1@O1S21O3O1S22Q!sP'f:f1O1Q!s?%!{+'11x!{+$1O2O2!z,$M:S23Q1>!s%$Fg00MTS24Q1mg00NWS25p,2fxf<Q1^Q1<!u:11!wZ-!y1/!s/+zO1S26O1S27!uI$2!#5Q$29!x/3O1S2:Q1bO3S2;f:g00OXS2<O5Q!tO'0g00PcS2=!v1$34;S2>f9O1!tf:!s2-!t<9?!t<&@!sg41!uO4!sm%8!sm5!sq%A!sq&Bn010!s#$20000f:Q2<O5!yU$Q!#7B50O4S2C!sC$Ef0!zR$Q1\Q2=Q!uP%g00S\S2D!sg&\Q1=Q1]f!uh%5Q1a!tE&EO2Q1dQ1eQ!#366|O1S2F!ty'GO2S2Hg00DLS2I!sP$7O1S2JQ1HO2S2KO2S2LO1S2M!tE;MQ1fO1S2N!tM&O!tM&w!#6o6!vg%!#5[$2PO1S2Q!vX/R!tE$O1S2SO3!t:82QO1!t7&T!u^,MQ1YO1S2UQ2K!sf%VO3O2O2S2W!{Q%Q16Q15O1S2X!vs%g00TYS2Y!y_$U`S2ZQ2XQ2EQ!s/&O!s/'Tg00V@S2[Q2XO1S2\O3O3O3S2]O2Q2DO3S2^!ty,2f1O2S2_Q1]f>f1O2O3!|z'21r!|z$!|x$O2O2i231RpB0123O2f0Q1lQ1mQ1pQ1qQ!#4o>:f9O;!wS$sf;!y>&tQ1uf<f;!wl&vf;Q1yQ!#39%Q!~e/=!~e4!~`/!s}&<!s}/=f<!s}+<!s};>!s}>Q!#3X,Q24Q1m!}}+@Q2;f>Q!~91Q!~4$Q2>f=O1Q2@Q!|Y4>!|Y-!|B<!sc$DO3Q!xs+2XQ!ws+!wj%B!wv%`!wm'!wh1!wc/sf>!v3/@f?!v3+?!v3;A!v3?!sq+Af@!sq+@!sq;B!sq<!v|>DQ2;fB!v|<A!v|:B!v|GA!v|FF!{h/!vy=!u|$CfB!u|+C!u|;E!u|=!s`%D!s`;F!s`:!v\>HQ2;fF!v\<E!v\:F!v\GE!v\FJ!v\IvfF!uk;I!uk:p,3HLbg00V`!#3m$!#3f-O4!tx$!#H'%p,1SO2S2a!s5$ep,1Sg00WbS2bO2S2cQ1LQ!#If%!#;o&!#8#$dO1S2eO1S2fO1S2gO2S2hO2O2S2i!t//g00XjS2j!#K2'2k!t9%Q!s:'!te&2S2lQ2hO2S2mO2S2n!#@-$Z7S2oQ1GQ2c!sX+O2!s7$l!u3%O2S2p!sS&QS2qp,1F!#;b,27!tE%r!u;$8O1S2s!x+&!sQ3!#:j5!s2/4O1S2t!#:i$uO1S2v!#:w&w!#;+'2S2xQ1N!t/A1Q!sX1yQ2JO3!sU'!v623!y%%S2zO2S2{O2S2|!{<>MQ2;fK!{<<J!{<:K!{<GJ!{<FO!{<H2iQ2|!t:$nQ2{!uE>QQ2;fO!uE<N!uE:O!uEGN!uEFS!uEI!u<$1FQ2pQ2z!uE>UQ2;fS!uE<R!uE:S!uEGR!uEFW!uEIpQ2zg00[Z!#@@HUfTfJO<!}:%\_S2}!s^/fU!sU'fTO8!sK%]jS2~Q1m!sB%fTO4!s>%_4S30fT!#Np&`KS31!sM'p!sM&Q1t!tY-fU!#9M'!sr$Q2b!s7,!|Z4Q1=!#6='!sg'0!#6B'S3!#6[,W!#B#?!s$'!wX$!ue1!#Pl'fU!ue$Q!u`%!s=$fU!u9%30fU!x,%!uV%V!sV&!uV6V!uE+V!uV3V!uV8!u;/X!u;F!zm>ZQ2;fX!zm<W!zm:X!zmGW!zmF\!zmI!wF1X!wF+W!wF/Y!wF$X!wF+X!wF/Y!sV$X!wF7Y!w5+Y!wF3Y!wFD[!wFG!tq+Z!tq$Y!tq+Y!tq/Z!tq$Y!tq7Z!t`+Z!tq3Z!tqD\!tqD!y7>^Q2;f\!y7<[!y7:\!y7G[!y7F`!y7I!v|$\!v|$[!v|+\!v|/]!v|$\!v|7]!vk+]!v|3]!v|D_!v|E!t\%]!t\/^!t\$]!t\7^!tK+^!t\3^!t\D`!t\B!xX>bQ2;f`!xX<_!xX:`!xXG_!xXFd!xXH30!ss$!vg+a!vg$`!vg7a!vV+a!vg3a!vgDc!vgC!tP+b!tP$a!tP7!t?,b!tP3b!tPDd!#U>@!x7=fQ2;fd!x7<c!x7:d!x7Gc!x7Fh!x7I!v[$d!v[$c!v[7e!vJ+e!v[3e!v[Dg!#XsD!t;0f!t&+f!t;3f!t;Dh!#Y1XjQ2;fh!wn<g!wn:h!wnGg!wnFl!#U3I!vF/h!v5+i!vF3i!vFDk!#YDBvfj!s|3j!s|Dl!#YOVnQ2;fl!wB<k!wB:l!wBGk!wBFp!#UqJl!v/3m!v/Do!#YZBn!siDp!#YcTrQ2;fp!vp<o!vp:p!vpGo!vpFt!vpKp!utDs!ut:g00aT!#MGHrfqfg!#MG&b[S33Q1mfrQ2rg00c]S34Q!s%7g00d<S35O1O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<g00d[S3=fqO1O5Q1FQ!t4'!#W6,9O1O2S3>Q3<!un+!sS12xQ36g00f6S3?!sr52yQ38g00gPS3@!sE%g00hlS3A!sG&!s|&!t=$3O1!u@$5!v|'Q!#}m&ioS3B!sf$2O7O!#<4-!t7$sQ2rQ3<Q3=fr!tQ1sQ!u4=s!u4%Q3?!s\5!u/$Q3@!s@&!t}%s!t}HQ3B!s\$!tx+!{^>wQ2;fu!{^<t!{^:u!{^Gt!{^Fy!#<\H!v3$u!w',t!vM1v!w'>v!w',u!s@4!w''u!w'-v!w'Lu!w'0!s~+w!t\>w!t\,v!s@4!t\'v!t\-w!t\Lv!t\,!x_>{Q2;fy!x_<x!x_:y!x_Gx!x_F}!x_Ny!vg>z!vg,y!s@4!vg'y!vg-z!vgLy!vg-!s|+{!t>,z!t>1{!t>,z!t>-{!t>Lz!t>'!w}=p+01@Q2;f}!x$<|!x$:}!x$G|!x$Ep+01B!x'N}!vO,|!vO1~!vO,}!vO-~!vOL}!vO+!sz'!v>&!s}'~!s},!s@&!t$J~!t$%!wOADQ2;!v+$!wR;p+01!#u39!s^,!wXA!si+!w[EF!w[M!tL&!vE&!t2&!vH/C!vHK!sp$!vK%g00kNS3C!si&!$,0$+01Cg00lVS3DfVO6!t1,D!#q}+n0S3EQ3D!#={$FQ2J!#=b$oBS3G!s>$!#<n&10US3H!tp%3D!uS$7g011mS3I!s~&E!tF'DQ3DfW!tA/EQ1eQ3FQ1NO2!t3%Q!t-335S3J!sd'!t-%Q!t%+F!t%'Eg014MS3KfX!t-/F!$-l,3EQ3K!#ra$!t<1K!t<'Q!t7%!sN$!t7&!vZ'G!t7'Fg015gS3LfY!t7/G!t4/L!vU%M!t2-L!t2,!vK$FQ3L!uC3H!t2'GQ3LfZ!t,/H!vF$M!u03L!u02G!s|+g017AS3NQ1NQ2gO!$@9$H!sf$S3O!#v_$!s?/2hO2!zf+000!sH&!sV%Pg017iS3Qg018ES3R!s|%f1O3pB0000i242Ha!{:$4Q3PQ3Q!t0'!s}/!sC$N!#xc&:O1S3SO2Q!t]+!s4$!tv&LQ1N!s7$S3T!th2!t-%!tS%3S!tS,!tM6!sb0124Q1bi256__sat1pB2125i26!s6%2!s6$6i27!s6%3!s6$7i28!s6%4!s6$8S3U!t-$RQ2[g018iS3VO1g019US3WQ!s3&:5S3XQ1Rf!xw$Yg01:SS3ZQ1R!sE$;1S3[g01;US3\!s;'<@S3]g01<_S3^Q3^g01=?S3_g01=_S3`!{u%>JS3a!s1&mS3bQ1RQ13O2S3cg01?PS3d!s9$M!#yu&!$C9&3eO2O3g01@3S3fQ!sk$!s+'cQ!s\&iO2O3S3g!s6'!xm$hO3O4g01@ZS3i!yq$A:Q!u-&Q3_O2S3jg01A\f0f2g01BNS3k!$5`$S<S3lO2S3m!#6>$g01Bhf0f2O2Q3lO3dg01CT!t9$Hf1O3O4S3ni294__ff!w7$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xn$<!sr$\!s+$ef0Q3eO2!~b%f0!uU$S3o!uM$O3!y%$<f0p,1SO1i2=7__arith!s}$=i2>;liafast_de!tI%>!t%+!~J%eO2S3p!t-$j!vK&q!w&$D3S3r!vy$q!s+$!}~'Kf0!}u&1U!#58'DQS3sp+01J!#7]$i2?1z!uD$?f4Q3pf0!~i/JQ3p!sj2Q!se%I!#;i%!z`-!zN$Q!zV&Q3YQ!zB&Q3[!x0,]Q!z-$Q3_Q!y|$!y+4!yb+2!$$h31!$=n$3tO1S3uO1S3v!$<d'3!$$9%S3xO2O3Q!z4<!$$m&!sW,y!sW%!z8$Q3iO7Q3jQ3n!y$%!xt%!xk%!xc9x!xc-3y!#8@%!x`3!xU%!xF8xO2S3z!#92-!sk'S3{O3Q!xJ&{!xJ0M!xJ,!$P~&2d!uG'|!x\+F1S3}p+01L!wu%!xW&5Q3z!xW1LQ3z!#8:&!se&Q!s`%K!xW~!xW%!$1$'!$CW&3~!s/&40!x:J!sW+1!x:`40!x:-41!x:T40O2S42!x:-!sk+S43!x:+43!x:0O!x:/3vO1S44!x0+GQS45p+01N!x0242!x01NQ4!#=D&!se'Q!s`%M!s`&,3HspQ1FQ1Gg01HoS46!$Oz$2S47Q1G!$O_$2hO2S48O2S49p,4HPBL!#;n$!#\W%2p,3Hcfg01J?!#\%$!$T-&!#]%1!su%46O7Q1FQ49Q1!$31+w!sC+2S4:Q46O3S4!$D<$v!sw%Q!s=+<!s_$!$5s&4:O2!tz'p!$5o&4=!sG'l!sG0!#PA+!sL$>O2S4?O2S4@O2S4A!#IV@V!#IV%T!#IV>S!#IV<T!#IVIS!#IVHX!#IVG49Q4A!w6$;Q4@!uWAZ!uW&X!uW?W!uW=X!uWJW!uWI!$%|H!uN%1FQ4<Q4?!uWA^!uW&\!uW?[!uW=\!uWJ[!uWI!#~DH!uN%1FQ4=Q4>!uWAb!uW&`!uW?_!uW=`!uWJ_!uWI!#{CH!uN%!t0%1=!sa'!$R{%2s!$Rv$4BO2Q1d!#6o$!#mM%!sU61MQ3tO1S4C!s]&D!s]&4last!s`B26O1S4E!s`&FO!$T7%p,!$A]2!$AZ&!$A@&!s$'S4GO2O1S4H!t6@1{O1S4I!t6&J!t641!#;L0fO1S4K!t2,LO1S4M!t7%NO3!t49!$W^%4!$W^&xO1S4P!$B4&!y\Af!y\&d!y\?c!y\=d!y\Jc!y\I!#|hE!zR$!v#0fQ!yHBgQ!y2EgQ!xt$!x=7gQ!x#$!wG4gQ!w9$!w1-!s_2h!tFFh!tF=h!tF:h!tF1!xOAj!xO&h!xO?g!xO=h!xOJg!xOI!#}II!ud-j!vcFk!vc=k!vc:k!vc2!s]2l!sx=l!sx:l!sx/!w[An!w[&l!w[?k!w[=l!w[Jk!w[H20!w[Tn!v==o!v=:o!v=0!s[120!s[920!s[,!vp@22!vp%20!vp?o!vp<!s^&!vpEo!vpI4!vpS22!ux:3!ux-!vS24!#9],zO1S4Q!#8W%R!#8W%!${D&1S4S!s}2!sb-2tO1S4T!sb&U!sb$g01KQQ1jg01KoS4V!$ih$2O1S4W!wQC6!wQ&4!wQ>23!wQ=4!wQI!si%!wQE8!#9IHn!v=06Q!vc$!vU47Q!v?$4WO3g01LMp!$%k+HUB!sS&Rg00R\S4X!#M/$sO2Q1H!sW$MX!sW5K!$]9'g01Nc!sG9!#L;,g01Oo!sL9g01Q<!sN-RD!st:!%%N+g01SR!u<9Q4X!sO+!u<,!v<&CQ1bQ3Q!#Ug2g01WnS4Y!#U^%!#bf&24LS4Z!#Uv8!#V5?!#UA$HO2S4[g020GS4\!s<&4CO2S4]!#UA'!sn?4]g01XLS4^!sy'UO2S4_!sc&!#V$<!z2$GQ1H!t=$Q1K!up$UO2O2f0!#`M&@7!#`M%!s7$@S4`!#57%!#iP$V!t?$Wp+02;O1Q4CO3S4a!st&aQ!%&s%!ys%Q!vu9Q!vp2Q!vkW4[Q!v[,QO2S4b!v[IbQ4^Q!vKQQ!uU&Q!vK2!v@'c!v@;<O1Q4QO3S4d!si&d!v@-8Q2N!v@~!v@/2NO2S4e!v@Ie!v@T2N!uU%2N!v@:f!v@;=O1Q2NO3S4!#pc%4g!v@&g01T`S4h!sO&>!z'$f2!#4D+1V5S4i!sE0O2!t'0!s;&3O3Q!sn+?!wY$!sn,Q!si+!s@%!si2!s;&!si0@!u&$!si7!s@%!si2!s;&3O3g01Y3S4j!sE0A!|T+k!~z$g01YUS4l!t&'k!#6m%0R?S4m!s6&2O2Q4m!sn0B!sn&!sE$Q2=Q!si+!sL/C!sL-!#;@AI!#;@%GQ2<O5S4n!#;C2g035LS4oQ4og00QaS4pf2O1Q4p!tj3F!vd&!#5S%qO1S4rO2!sP:2N!sP&O1S4sO2S4t!#<L:G!#<LC4t!#<EFK!#<E4S4u!#@s31!vp6D!vp/S4vQ!xN2E!~b+w!wa%!xI,!s7$3Q4m!s1&!xD$q!x&<G!vd-!x&BM!x&&!$m<$S4x!#@G34oQ!wu<J!wK/S4yO1S4zO2S4{!wN;!$nLD4{!wNG!$nK5S4|!wNHH!v</S4}!wN3I!#3p'~!wN3~!wN,~!wN+y!wN<K!v=-!wNBQ!wN&!$oE$S50!wN5!wK%!vv:!$o}D!sf'!vzE!$p$5S51!vzHL!uh/S52g01Z8S53g01ZYS54g01[aS55!#l/$2Ng01\gS56p+02Pg01]kQ1RQ2ZQ1R!#Dt$Z!s6$!$0h&!s5%1H!s/;!#S2%!sN=x!siD!s/-!#D3'[Q1RO1!%2]$!s$9S57g01^HS58O3S59g01_OS5:!|q$O1g01`WS5;O4S5<O3S5=g01a[S5>Q2Dg02fhS5?g01eeS5@!#^_,2!s/4!s%~!s%N4L!#aL0!s$uS5AO1S5B!s8/CO1S5Dg01fmS5Eg01d]S5FQ!$Mi9!s%U<O1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_Q5@Q1iO1O2S5`O4S5aQ2ZQ54g02gZS5bQ5_!#ey/2eO1S5c!v;'dQ36g02hbS5eQ35Q5@Q4C!st%fO4S5g!st%Q!z1&35iS5hQ5f!tE$HO1O4S5i!sJ/Q5?Q!zK0!zE$!wX1jO1S5kQ!t~%l!sd'!ty12f!sT'mQ36Q!tl,Q!tl%nO4S5o!tH1hQ5n!tg/p!tg@!$%l&5AO!yX0qO1S5r!tl&s!tl9!sc&9!sX%t!sa'u!ty02N!ty%vO4S5w!tZ,3lg01bcS5xQ5v!t~/yQ2[Q54O1O3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61O3S62!$#Q$p-0Q!$#T?g01o?S63!#Hc7!#Iq8g02=RS64!sB7f3O6S65!$$RV!v[/!%-v$u!wC/!vd$66O2S67O3Q4\g0224S68!sr$hQ10!y-%3S69!#J]'S6:Q20Q3^O!$&5Bg!#Kw+5CO2!sh'8!$%0@i2A4__p!$47$AS6;!w6&1Ff1!%4$$f0Q66O2Q!%4^%6<!s=&1!$4I$6=!t=$!#;_,<!s+$AS6>f0Q2ap!$>_$24O3S6?!#LH,>!$#g$i=S6@Q5<Q5`O2S6AQ!s4&DO2O2eQ!#;^+!s<$aO4eS6BQ53!z-$=Q5gQ61g02k5S6C!sQ+1jQ1U!#<n%MO1Q4C!#px&5dO2S6DfyQ4`!$-Ks5dO2O3S6E!$-&,gg021QS6FQ!#Wl'2JO2S6GQ4]O3!$,xX5dO2Q1eQ3oQ2IQ2JQ4CO2!$,y@S6HO:Q23Q3W!%Rt$6IQ6I!#AB%1?Q6IO1S6Jg02lKS6K!vi&OQ1dQ6DO1S6LQ36O4g02mKS6MQ6If0O2S6N!#Pc+2mmS6Of0O1Q!#=}$NQ35!#PS%O2i2B2bs!uE$BO2eQ23Q!tQ/6JQ!tD11e!xy$6!#D9$59!sz'O1Q5;O4S6PQ5_O2S6Q!xC&!wi$6O4Q!tb,Q!t]&6@Q6PQ5fO2O3!#C5%B!yt6g!yt$S!yt-iQ60!y=,!s%22ZQ3Vg01kVS6Tg01lBS6U!#Se$lkS6V!s1%mTQ1RQ!#dg'S6Wg01jmS6X!y$$:O2S6YO3S6ZQ!sd$Q!s_$Q6WQ!sH&9O2S6[O3!s6'5O2S6\!#Rr%n5S6]O2S6^!t]%Q6T!sm'Y!s/'[Q!sU%Q!sP%_!sP'!s/+^!s/4!sJ~!|{'!#Dh<!s$%S6`!#b&,naS6!|_$!s+/!$F-$4O2S6bf2!#[?&O4S6cf6!sD&3O2S6dO4S6ef1!sd6!vl$f!sU+6O2S6gO4f6!su,O4S6h!~o+!#9a9!#3-@!$Fr$fO2S6iQ3fQ4[!~U&S6j!#8/'!t$XcQ3fQ6i!su+k!suBg01ocS6l!t9Va!uA,3tO2S6m!uO'7O2S6nO3S6o!#:w$0nS6p!up-!}_$q!#;v&}O2S6rO3S6s!#_<G6qQ4\Q6m!#;],t!vTC!uXc18O2S6uQ67O3S6v!tO$!t|Pu!t|-w!xR`4[Q4^Q6n!xR+x!usw!uZ&m!uZIo!uZ4y!#@7Ic!{f2zO8!s$%S6{O8!#@?DC4__x!#7j$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__x6!s4$GQ!#7s41\!~l$!#TT$6|!s6&1f6O3S6}!$>W%1ef6f3O2Q1wf4!{-&~O2Q1Gf4f6O2O2!sO-!#An$1wf5!sP%70!sP%5!sP&1KQ1Hf5!sZ/8!sZ$S71f9!sR$Q1ef9f6O2f8!sY%!tc$6!ts%7!$Vb/!s+>!#Br&C!s+$D!s+$E!s+$F!s+$GS73f0!#W[/O!#e/&74!$Bn,!%e{'3PBL!#f8+!sS&2S75f:f@f^f_fop+01lO<!#Cw0\Q1R!#=^%M!#>Z&!uC&6e!#=I&!#D-$fO2!s1'!#Jc%2S77O3S78!#=N3iO4S79e!#=N,lQ5~!#J_I!|R<!#HHVj!#HHK!#H@%7:!to&!#H#$6=!sj$!#Gu57;Q!#Ge3Q!#GU+k!#GU7lO4eS7<!v7-oQ5}Q!#GP>Q!#GP'mO2S7=fyQ4c!#GPtmO!$NQ0gQ!#GH$6GQ4bO!#G=Zm!#G=2Q!#G=C7>!#G=$!#Eb?7=O1S7?!#E5:!#Fl-Q!u3$2!#FfPQ!v/%!#F>Bn!#F>Ao!x]$@!x]-pQ5|!#F>;!#B?+!#AN/6cf6!s1&!#A9%f3Q6gO4S7AO4!#A{16f!#A`-S7B!#Ao17C!#Aoe2QO2S7D!#9/07E!#Aoe7D!su+F!su,!#9~E!#9v$!#9n$!#9f$!#9^$!#9V%!#6O8QO3S7G!#6OI!uj$Hf6f?!#6ON!#l3'7I!#6O1nO2Q!#6?$J!yO4pO4S7K!#6?-sQ5{!#6?~!#6?:q!#6?Q!#6<3q!#6<6!#69?r!#697s!|Z$L!v1-wQ5z!#69>2N!#69'uO2S7MfyQ4f!#69tu!#69=e!#69[u!#6912N!#69B!#66FM!#5&<!#63,!#}x$!#63Uu!#63Ev!#63Aw!xW$N!xW-!#c1'!#68M!#Pk+7B!#6=36Q6gO4!#5f$O!#5ffdO2S7P!#5f1Q!#5ffP!su+R!#5f~2O!#yH&7S!#5fH2NO2S7Tf2f>!#5fM!#vw+7U!#5f1v!#5f'V!y&4yO4eg0250S7W!y+%O2S7XO6!s$3g025QS7Y!sd/!#j&%aQ62O3O4S7ZeQ7Zg026XS7[!sB$!t<'OQ6PO3S7\!s['y!s/'!#jq'!#kk'!#l_'!#m/'!#mt'!#nc'!#o8'a!#k4+O3S7!#bG$3S7^!s/'_O3S7`f0O4Q!u4+OQ6PQ7`O4S7aeQ7ag027fS7b!vV$!$@F&RQ4BO2S7c!$S+<2RQ4DO2S7d!$N&0S7e!sP6FO2S7fQ4!wk$g!sG6JO2S7hQ4!yD$i!sG6OO2S7jQ4!vi$k!sG6RO2S7lQ4SO3S7m!sG6UO2S7nQ4WO3S7o!sG52EO2S7pQ1kO3S7qQ3QO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2f[Q7bQ7eQ7wfW!s1$gQ7vfS!s1$iQ7ufO!s1$kQ7tfN!s1$mQ7sfK!s1$oQ7rfJ!s1$qQ3Qp+02IQ1b!#3J$!s$,!tw,!wU$!#d^+R!#d^+O!#d^&7xQ5_O2!wv1!wi$Q6@Q7xQ!#y-45^O1S7yO1S7zO1S7{O1S7|O1S7}O1S7~!st4f!st-EQ!#wg$4GO1O2S80!sT4h!sT7M!sT%1!sT4j!tx9!tY$82O1S83O1S84O1S85!sd4l!u^?!s[%6O1S87O1S88O1S89O1S8:O1S8;!st4n!st+g028^Q5`!u2$!#fb%!u7$<!s[4p!tQ-`!sD&3Q!$+r&!s$'S8=eQ8=eg029fS8>Q7x!zB&Zg02:nS8?!#k3$;NS8@O2S8Ag02<VS8BQ1RQ8@Q2sQ5_O4Q2ZQ8AQ!s=+4CQ7~!s=6EQ80!s=6IQ81!s=51NQ85!sT6QQ8;!s=6TQ8<!sk6aQ5`O4Q2[Q8A!#g/4S8CO3S8DeS8EQ8DQ7bQ1FQ2aQ1Kp,!&#b5!s%~!s%IZ!#x52!#xE38F!sIC!s$AS8GO1S8HO2S8IO2S8J!yn$FQ2kQ1K!$2'+!sH%KO2S8L!sH&!$C}%!s?$M!$Ns%!sM%NO2S8O!sM&!sB+1MQ1TO1S8PO2S8QO2S8R!sJ4[O2S8SO2S8T!t5/!#8:&2S8U!wt$!$3A$1!t8$VO2S8W!t=68FO1S8XO2S8YO2S8Z!ta72Q8G!v$%!tJ$\O2S8]!uY1xO2S8^!sZ$x!uY&_O2S8`!sv9!s%&!$%f&3t!w93aO2S8bO2S8c!se$c!sn63uO1S8dO2S8eO2S8f!sG$!tg+J!sP$!$5K&!u1%gO2S8h!u1/g02=6S8iQ1RQ35Q58Q1HO4S8jO2S8!xO$8j!sc&lO2S8m!un0!s^&!%AO$!sc,nO2S8o!sc$n!sc&pO2S8q!sc76!s^,rO2S8s!s^$r!s^&!x?$u!s^77!s^,vO2S8w!s^$v!s^&!wW$y!s^78!s^,zO2S8{!s^$z!s^&|O2S8}!s^79!s^,~O2S90!s^$~!s^%91O2S92!s^7:!s^+93O2S94Q1KQ93!s^&5O2S96!s^7;!s^,7O2S98!s^$7!s^&9O2S9:!s^7<!s^,;O2S9<!s^$;!s^&=O2S9>!s^65G!s^,?O2S9@!s^$?!s^&AO2S9B!s^7H!s^,CO2S9D!s^$C!s^&EO2S9F!s^7I!s^,GO2S9H!s^$G!s^&IO2S9J!#@{$9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9!sI$RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9!t0$\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cQ7bQ2aQ8I!#W5a!$Tu]c!#M'&9dQ65O7S9e!#M3'9d!#fhI9f!$0&'Q1Sf!zk$g!wU%f1!#fq79hf!%Ek$!#VT$!$0U'S9i!$/|&7O3!#Lo/!#ZP~!#ZP,cQ!$^>'8HO2S9j!v@+k!v,Kl!#ZY,Kf!#:Z$!u{7m!$2e/!ug2O4S9nQ7bQ8LQ9b!yA$kQ8K!#Tg%9fQ!vb$2!%lW,+023!sj1S9o!vV+!s%%Q!#UB-!$&52!$&c$8O2!s716O2!$&E/9p!s`&9p!$%$-S9q!#eK:4Q6dO4f!$\o'O4!wvD!#yNC!#xyD!{}:!$:|96O6!#{CG!$9x&S9rO7!tQq7O6S9s!#^qI6nO3!t_2t!t_s8O6S9u!#|KG!tT,v!tT-9k!#{I&!#Y\YAi2H4__p!#]{$Hi2I4__p!#{\$I!{<:!#yi&3!#zE'2Q1}!#y\$Gf2f3!#zB,!$zt$f6Q1Gf4!$=`%Q1Ff8!sj'f4!$=x'Q1Ff:!s>&7!#zm$9w!sB+Kf5!~G1!#zRTA!s+$H!s+$I!~z$Q!&LT%}!%?-&9x!#\92!~]'fbfrfs!~c$!#3T$!#\-/O4Q7bQ8OQ9a!s/$MQ8Ng02>6S9y!vV$Gg02>d!s1+?YO3S9z!#<0%{Q3kg02@>g02@dO2S9|O4S9}!sq$RQ9`!sz'QQ9{Q!sC%~!s:$TQ9_!sC'S!sC+:0!s:$WQ9^!s/$UQ8V!#5/11G!#H2'!%^_$O2!s7&p,5Hlast!#8no!{~;5!#8}D\!$Fj,!$xO$!$+h&!#9iOh!#m3V!$Ec%f0!tL-!zJ$1Q1N!#9k6f0Q8U!vg@O4S:1!w\$ZQ9]!x&'Y!x&,2!s:$]Q9\!sC'\!sC,3!s:$`Q9[!s/$^Q8_!#@k~!#@k96r!#@k/Q65!wSK!#AM$!$7G%!$L4'OO2O3S:4!wiPS:5!#AM,GQ1}f0O2f!&Vt%1HQ1wf1!&re$:6!#>_7:7f0Q48!&vk$s!{V~!{VR!$ND,!vtI:4Q4^Q!#B%'!{IZ!#6h'Q:6!#B29f0Q47!#5t&Hsp!#AE1:8!#5^%cQ9Z!z|'b!z|,9!sC'YQ!s2&fQ9X!sO'e!sO,:!{j'WQ!{Y&hQ9VQ7bQ1JQ8g!#4z2Q!#S0'p+02N!x8~!x8P^Q!$Si+<O3S:;!#4iX!#GT$[!$2?R:<!xQ0Kf0Q1P!#4o+8[!{{9=f0Q1J!vp?!xS&mQ9U!s/$kQ8lQ!#;-&Q9zQ8jO4!x8$!sE$qQ9T!s/$oQ8p!sN1n!sN/uQ9S!s/$sQ8t!sN1r!sN/yQ9R!s/$wQ8x!sN1v!sN/}Q9Q!s/${Q8|!sN1z!sN-92Q9P!s/$0Q91!sN1~!sN/6Q9O!s/$4Q95!sN093!sN/:Q9N!s/$8Q99!sN17!sN/>Q9M!s/$<Q9=!sN1;!sN/BQ9L!s/$@Q9A!sN1?!sN/FQ9K!s/$DQ9E!sN1C!sN/JQ3!v6$9HQ9I!sN1G!sN'!#mH4!s$'S:>!sA=?O!#mr&!#]7+AJS:!#mt&S!#mt+P!#mt&:AQ5^O2S:B!#4'%BQ8!$r'$!#Vu-:@Q:AQ7yO2S:!%/+%:C!sO>zO2S:D!sO&D!sO>{O2S:E!sO&EQ8P!sO;|O2S:F!sO&F!%$}%!sO7}O2S:G!sO&G!%_h$!sO782O2S:H!sO&HQ8X!sO;3O2S:I!sO&I!~i%!sO84O2S:J!sO&J!ul=86O2S:K!sO&KQ8a!sO;7O2S:L!sO&L!sO>8O2S:M!sO&MQ8d!sO;9O2S:!%,P%:N!uC>:O2S:O!sO&O!sO=34Q8:O1S:PO2S:!%1l%:Q!sW@:PO1S:RO2S:!%vF%:S!sWARO1S:TO2S:U!sW&U!sWATO1S:VO2S:W!sW&W!sWAVO1S:XO2S:Y!sW&Y!sWAXO1S:ZO2S:[!sW&[!sWAZO1S:\O2S:]!sW&]!sWA\O1S:!}S$_!sW&_!sWA^O1S:`O2S:!%8k%:a!sWA`O1S:bO2S:c!sW&c!sWAbO1S:dO2S:e!sW&e!sWAdO1S:fO2S:!%3r%:g!sW'!#vB4!s$GS:heQ:heg02BNS:iQ:AQ2ZQ8?g02CWS:jQ1!yo$kQ8BQ!s4$Q5^Q8HO4S:lQ2ZQ!s@/7y!s@&m!s@4z!s@&n!s@4{Q8PO4S:o!s@4|Q1[O4S:p!s@4}Q1NO4S:q!s@382Q8XO4S:r!s@43Q8!st$s!s@44!tj&t!s@46Q8aO4S:u!s@47!s@&v!s@48Q8dO4S:w!s@49!tP&x!s@4:!s@&y!s@3:P!s@&z!s@4R!s@&{!s@4T!s@&|!s@4V!s@&}!s@4X!s@&~!s@4Z!s@%;0!s@4\!s@&1!s@4^!s@&2!s@4`!s@&3!s@4b!s@&4!s@4d!s@&5!s@4f!s@&6Q2[Q:kO1S;7!#|62!s$GS;8O2S;9eQ;9Q7!$]O$!}3'!#=x$RQ35f0O3S;:!}/%;:!#;|%S;;pB112!%/7$!s_7!#tB$!sd%<!sd&<!sd+=!sd%S;>!sg<6!sb%?!sb&?!sb+@!sb'A!sb<7!sb%!#?v%;B!sb+C!sb'D!sb<8!sb%!#?7%;E!sb+F!sb'G!sb<9!sb%!#>P%;H!#<3%S;I!sb'!#pa%;KO2S;LO2S;MO2S;NO2!$'`$D6S;O!$:Y%R!v^$2Q;;epB0121Q7bQ;>Q;NQ1RQ;O!&%>$!sM,=!sM/AQ;M!sM'}!sM0@!sM/DQ;L!sM%g02ENS;P!sR0C!sR/GQ;K!sy&45!sM0F!sM/J!$A-$g02FlS;Qf0O1Q;I!sH'!#En0!vh2g02HGS;R!#EC%U!#EC+R!#EC&;S!zS+T!w,&T!%Hj&!zP8;RQ;S!zN1!#>>%;U!s_G!zF&V!sZ&V!sZG!z>&!#>u%;W!sZG!z6&!'S-%;X!sZG!z-&!#?T%;Y!z-&!sZ&!#;c0S;ZeQ;Zeg02ILS;[!w&&T!w&,Q!w&+\!#3{235Q1[O!#4T3!$#`&!sB86!s=97!s=98!s=99Q8dO4Q!#580S;]O2S;^eS;_Q;^Q7bg02njS;`!$?t%SQ;SQ8Bg02K^S;aQ2=g0302S;bQ5_Q5d!$+5&1Q!%,z';cO3S;dQ2DO4S;eO4S;f!#M}%!w9%6DO2S;!#w\$!#w;$;cO2Q1PO2!#WGa!#yH,!#_aFE!#VCP;h!tg&!#yh&!%&`$5!y@'!#V=2;if0Q!#y\+9!#y\~!#y\<!$Qn0;cO2!#r'$!#Yx+!$U9T!un$!w{+!#^Z7!#yc+9!#Y$3!}3+!%#D$;S!%#&$;j!vj&!t1%Q;j!t2,O2eg0318S;kQ;SQ;dO2eQ2=p-0g032=S;lQ!z\$Q;eO3g032ZS;m!{&-g033^S;n!sL-S;oO4Q!sv&oO2!%ER,101eQ;feQ1bO4g02JUS;p!{x/2ZQ8?!sr%O2S;qQ;eQ2[Q;qO1S;rO3S;sO4S;teS;uQ;tg02LdS;vp,2fxQ1mg02N0S;wQ5ZQ2ZQ2=Q2D!s/N3lQ2[Q2=!#{S%;x!s,%y!s,%zQ2ZQ1?Q8@O1Q6MQ8@Q5fO2S;{!s?6nO2S;|!s?6vO2Q2[!s<'O1S;}!#39&~Q8CQ;8Q;sp+02VQ57Q58!#5P%SO1Q5;Q2:!%Im%TQ2<g02O@S<0Q5@Q2AO1S<1!v_$@Q5F!#5L$!s4,!#5]$O1S<2!s<&85!sE-7O1S<3!s7-8O1S<4!s7-9O1S<!sY/:O1S<6!s7-;O1S<7!s7'_!s/&7~!t>';!s/'<!sJ'!$G=&2GO1O!tf'5@Q2R!u2,@Q2U!u@/5M!s40N!s40O!s40P!s40Q!s4+80!s/'!sF/T!sT0!tB1V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]O1Q2[!y&%3!s$CS<8!sGC9Q2[g02QQS<:O1Q:PQ!#:V$!#P+'!#Os'!#Ob'!#OQ'!#O@'!#O/'!#Nv'!#Ne'!#NT'!#NC'!#N2'!#My'!#Mh'!#MW'!#MF'!#M5'!#L|'!#Lk'!#LZ'!#LI'!#L8'!#L#'!#Kn'!#K]'!#KL';6!s/&!#>X-8!#>X=!sB86!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=85G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!#SXX!s$cS<;Q2ZQ;aQ;dQ2[Q;aO1O3S<<Q2[!#=P%;aO2O1S<=!sF'Q2ZQ8?!s%'@!#]P$<>Q:jO2S<?Q8@O2S<@Q8BQ!s4$!s/$>Q:jQ8B!sV%Q5_Q5uO4!$j&$5v!v4%!sYEm!sY+n!sYKd!sY+fO4Q2[Q<@!uX%AO3S<BO3S<CO9S<DQ7`Q3k!#_x$RWS<EQ3W!$br$2S<F!t+$!s9+Q!sU$O4S<GO2Q1\Q<Fg02S`S<HQ1mQ!#@>$3lQ;zQ;~g02TaS<IQ2:!#>N$g02Um!tn$7O2S<JQ;sO5S<KQ!$d3&8Q<GO3dQ3mg02VMS<LQ16!%`Z$6f1!%`a'16f2O1f1f0O!%Ek+VkS<Mf3f2O2Q!s/$1O2O3S<N!#ES$!sN%Q<M!'h}$!s/%!&P?$!sx%3O1!sA$!%a3%S<OQ<N!sB&4O1!t$$!sB&g02WU!+#^%3f0n20!#DG&12!s-%0i2J2b!$86$Ji2K2b!%N9$Ki2L1n!s1$LS<PQ!uW4<OpB112J!s+$K!s+$LS<Qf0Q1<Q2;Q1dQ2:O1S<RQ3!%ag$:!wO%!uR$!sK%!uT$Q1<Q<RO2O3dO4i2M1HpB212MS<Sf4f3!u4&L!%eq-g02X9S<T!#Qd%W!#Qd+T!#Qd&<Ug02Y>S<VQ<DO1S<W!wJ%FQ!'mz&Q!'mu$2ZBS<Xg02[JQ8Cg02\!|:$YQ<WO2O!'m[%<Z!$_Z%!%eV'Yf!z4$[O3S<\!#JT,2!tm%]US<]!#H4%UQ<UQ<DO4!%gx4W!#E1%U!%gx$<^!%gx,!$`j$!u>$^YS<_!u>&`O2O1g02_[S<aQ<U!se$g02`bS<b!sJ&cO3!%h9%!#U<$!x5$!&7`2!v]+X!v],U!v]+dQ!vP0!uw5Z!zu'e!ut2Q!uo+VQ<d!uo:X!uo&V!uo&f!uo5dQ!ub%Q<aQ<d!sv&!uP9!%k}@Y!t:&W!t:&g!%k}-B!s@,O!&1M>D!xw&h!%k^'S<i!%ka8[!y1%jO!%kd0<k!#Yk&!wU'f0!wQ3Z!wQ,W!wQ+l!wQC\!t?%mO3S<n!wT<XQ<l!wT:!&S8%2!&RX$S<o!wT5l!wT/l!sv&!wT3!uB0[!uB,X!uB+pQ<Wf1!uB51]!#5^$S<q!uK&]!s5%rO3S<s!uK<YQ<p!uK:[!uK&Y!uK&t!uK+1!uK'p!uK/p!sv&!uK1!yqA]!t2&[!t2&u!yq4[!yq>!yW;_!uq%v!yW3w!yW6!w5+]!w5,Z!w5+xQ<Wf3!w586!t3%y!tB&!&Ts%S<z!w2<\!t8&^!t8,[!t8+{!wL:!&WR%2!&Vr$S<|!v@+4!wL'{!wL/{!sS%!wL3!u657!u6%}!u6&a!u6'~!u6<]!u6&_!u6,\!u6'=0!u6:_!u6&]!u6%=1!u6+5!u6&=0!u6-=0!sS%!u60!yZAa!t0&_!t0&2!yZ4_!yZVc!v=$=3!yZ2=4!yZ6!vx29!sa%5Q=3O3S=6!vo<`!vo&b!vo,_!vo+7!vo:!&Zz%2!&ZB$S=8!ue+8!vo'7!vo/7!sS%!vo1!tT/a!tT&c!tT,`!tT+9!tT:c!tT&a!tT&:!tT+9!tT'9!tT/9!sS%!tT-!xCAe!t-&c!t-&;!xC4c!xCVgf!%~34=<!~t7!v;'c!v;&e!v;,b!v;+=!v;:!&Y/%2!&XO$S=>!u3+<Q!$~S-f!s{,c!s{+?!vU/?!sm%!vU0!t<3g!t<&e!t<&@!t<+=Q1d!#_L$=A!sH,O3S=Bf!'$8$1!su&!s[3!tq+g!tq,d!tq+CQ<1!tq+C!t$&[Q<:O1O3S=D!ty<h!ty&f!ty&E!tD+>Q!tq%!s@%!wi'e!x?$=BQ<PQ!#GA'BQ=A!#G9&A!#G92B!#G9'=A!#G9%!#G4$!}U'^!sM$AQ1bQ1c!s2%O2dO3Q=A!&q>%=Q=A!yL$!u43!&X}%2!&XE$S=F!u4+@f0!s?,O3i2N1b!v~$NS=Gf1Q2Bf0O6!sx5i!sx&g!sx&H!sx+?!{L&!s@%O3g02aeS=I!|A>k!ss&i!ss&J!|A4i!|AVm!|A7K!|A1f@Q7b!y`'!v4-!tE&!&[m-!+=p5@O4S=!${c$Ef@!t\&!$w5$!#6P&A!%1f$=MQ2MO3S=N!sD3OO2S=OQ2SO3S=P!sA0TO2S=QQ2VO3S=RO2S=SO2S=T!#E[%=U!un1`!un&!&\{5S=VO2S=WO2S=XO2f0Q7bQ=LQ=XQ!%6Q,f@!%6N$=Y!%6N,S=Z!u%0@!%6N$=[!%6N1=\!sM3FO2S=]!%6K$=^!sD3JO2S=_!%6H$=`!sA0!v1$a!%6B$=bO2S=cO2S=dO2S=e!{O&!ua%j!u#&f!s9$\Q1=f0!u2-!{/'gfsQ=Yf8Q4BQ3k!#Og$Q4BQ2]!x|&6!v-$\Q=d!t,3!ub$h!t,3!um+!t0'ifoQ=[f8Q4D!t0-D!t03^Q=c!t03!vE$j!t0/4H!t#,kfkQ=]f8Q4F!t#-F!t#3`Q=b!t#3!w$$l!t#0N!t#,mfgQ=_f8Q4J!t#-J!t#/!sv2!w]$n!sv0P!sv,offQ=af8Q4O!sv-O!sv-!$'j'=Le!z5$!|B%=W!zB3!{Q$p!%;i$=q!sA0UO2S=r!%;c$=s!tp3!s_$t!tp0S!tp,ufcQ=pf8Q4R!tp-R!uh>!t<$v!sv0W!sv,wfbQ=rf8Q4U!sv-U!uh0!u[&!uf$=UQ=VQ<h!s2$NQ=Sg02cWS=xQ1=Q=M!#:[/k!#:[+h!#:['yg02d5S=zQ<9Q2E!t2$1Q1dQ2HO1S={f=Q2EO1Q3k!sx${!uI$!v\%=MQ={!#8t+{!uJ/2M!uJ'g028AQ1R!sD$d!t$%Q2L!#:Q%1=!#3Y$Q1d!$$q&Q!%PYl2GO2O3S=|!%P\+=|!%P\,[O3!%P\X2GO2S=}Q1eQ=}!+Jf$!%PW>8!vP'{!v7$eQ1]fB!#7k%~f0O6i2O1A!sS$O!x8$PQ=RQ!x3&O!#Dp&yQ!wl&O!wl-RO1S>0f=Q2O!wl+>0!wl/OQ>0!wl+>0!wl0!{0+!s`&2S!#?$%!sP$2S!tz,OO2S>1f0O6!tu&!tl&Q!tl4T!tl-UO1S>2f=Q2T!tl,2!tl/QQ>2!tl,2!tl0V!tl3V!tl,2!sE$!tl'TO2S>3!tl,O4O4i2P2_H!sg$P!#:s$f:f1g02e9S>4f1Q2]Q2]Q3mf0O5O2i2Q2Hr!sU$Q!s+$2!$8P+i2R3Hms!t&$R!#Aw$i2S4__rc!s4$S!sW$Ri2T4Hinv!s4$Tf1f0O2n211100001012!s/$0!#EB$Mi2U3Hf!t@%U!sSEV2H!+Of$V!sRC!s+$3!sL'0!sL-!sO%i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!{K%\i2]4Hsc!&Z4$]!#L75!&K`7Q3lO!&Ka_!sg&!&Kb/!&K94ei2^4E13!'B[$^!sk%~Q52O1!%X`,!&An%!%Po,!%Q%'!%Q;'!%QM'!%Q_'!%Qq'!&=v,2DQ!&=q2>5!#lV'3S>6O3S>7O3S>8O3S>9O3S>:O3S>;O3S><O3S>=Q!&7h1><Q!&1+1>;!$5;/!s%5!%+D2!&0B1;O2S>>O3!sE'ZQ6\O3S>?!%+M&>@!si3>>!&0G,!%+w,>A!sP&!s/,@!s/4!sJ~Q!&0>J>B!%-X:7!%-X&!%lh17!%m,$>Cf7!%^017!&/u%7O2S>DO4S>EO4O!%/7Bg02fDS>F!#:`77QO6S>G!%/XC!&/vC!&/IC!%8y]!%^~+>H!%,F:9O6S>I!%-D-{O8S>J!%+o]!%_M%i2_4__x!'B|$_!s+$A!{h<72g02b[S>K!~{&7!&#F&2f7!#N=%GQ1Hf9O2f:!&$4/f5O2Q1wf6!&$g$>LO2Q1Gf6!&$4%!sO%71Q1wf7!%,k,7!&$T&KQ1Hf7!sy/:Q66O2f;!$<p&f;f8!tE%!#Ta&f8Q1H!#Mx,!s+M!%,a<!&%5%!s+$_!s+$AS>Mf0Q1KQ7SQ1[O2S>NQ7SQ!&%==75f2f:f@fA!%bv-@!w|$!$BO&76eQ78eQ!&$32>:Q!%}41>9Q!%wg1>8!#4yA!}n?!%wX87!%9Y+f7Q!}QHQ!}0E!%w7D!%vb,!{Ug!{M/Q!w~$!ws&!%va<7Hf2f6f?!ws@IeQ7JeQ!%ug2>7Q!%rn1>6Q!%mO-!#:g+!wx?!#9,4!#9L,O!#7]&!s/\!#8;8S>P!y;+!%nAD!xZFR!#6BY>HQ9u!%<pD!&=6E!%A2e!&9j,!#9k96zO6!&9V'>Q!zrj!#7;96|Q!#73'6}!#7#+7!&7f$!#6++7f4O2Q!&8^+7!#6u,9wQ!#76+7!#6n,6!sh/9!%=0$>Rf:!#6q':!t7$9!#6q,7Q1HO3!tc+!#6tuAS>S!}n+!}k<!%rT$!}i0>!}i01~Q7UO1e!s/$VO1!%r/2>5O4eQ!%qw6Q!%qr9>=O3O4S>TeQ>TQ!%qm$!%q]'>5Q7_O3S>U!%pO5>UO4S>VeQ>VQ!%cG'8JQ9cQ!%Kq7!%KD3!y36!%JS<5!#BW13Q6fO4!%JeP!#BO:EO6S>W!#Ac}!&0K'>XQ9s!~tF!%L^|9uQ!%Kq]>IQ!%Jvt:O6Q!%JF;S>Y!#49aA!s+$!#UW$Ii2`4__p!&Fy$`!zI?!~x%4!~x1!#4Z+5O2!#3p05!%J~$!&Fe+5!#4B,4O2!%JN&f6!%J_,!$[1&5f6!%Jw/>Q1GQ>R!%Jm,7!%JmH!#4HN!%K#/!s+$`S>Z!%K0'9x!u3$!&$Z,RO!&$Z%>[Q1[O2Q>[!%KF;5fD!%KJ3!#?e/O4Q!%17%!${#%Q!$r<%!$dU$;uQ;tQ!$Zn+Q;wQ5VQ!$ZiU2D!$Zi-!#>g+\Q!$Y]SQ!$YX%?O1S>]Q!$Tb'!$YX,!$YK4!$YC'!$Y;'!$Y3'!$Y''!$X{Pv!s/'!%w1$hO1!$V?/LO1Q<8O3S>^!#AU2!s$/!#z:&Q:PQ<;Q<<Q!$Hw,<CO9S>_Q>UQ3kQ!$FD3!s@$O4S>`!#<2$<FQ!$F?+VQ3lQ!v}%!$Eq/>`!$Eq$Q!$Ax<Q<TQ<UQ<VQ>_O1S>a!$AT7Q<XQ<YQ>!%2<$2DO3S>bQ!$@~3Q!$@y0>_!$#{'!$@_7Q<_!tD&c!$2U'!$@U$Q<b!s@&d!$@PI<dQ!u20>bQ!$?wB!tm/!$?]7!te-!$?]%!t]:!#_`5!$?C0@p!$?CG3l!vz&e!$?C+>fQ!$>o4S>g!$>r-<l!us5!$>>A!us/!$=|7!us-!$=|%!us4!tL'pQ>a!$=b,>bQ!$=?B!tL/!$<}7!tL-!$<}%!tL2!w97u!w94!$<c>>fQ!$<74S>h!$<:$<xQ>a!$;x,>bQ!$;X?<{!uK0!$:|7!uK-!$:|%!uK3!t:,!$:\>=0!t:/!$:$8!t:,!$:$&!t:0!v]6!$9f0!v]$_!v]A!$9:4S>i!$9=$>bQ!$8~?=7!u90!$8J7!u9-!$8J%!u91!$8J0=9!sx0!$7n7!sx-!$7n%!sx-!v17;!v14c!v1B!$7'A==!tt0!$6O4=?!tt/!$65%!tt0!s`%!$5s2?O1S>jp!$5s->k!$5sD=CQ>]!t=$!$5D2!$5&/!t$%!$5&6>k!$5&/@Q>j!$5&&?O!$5&1@!$5&'>j!$5&/S>!'<?$!$5,'?!$5,,?!$5,$>jO3S>m!#t^&jQ!$4?$@!$4?,!$3}0!wu$!$3}&Q!$3x4!$3^0!sT$i!xKB!$35K!st$!$35-!$2v2>eQ!$1p'>nQ=VO2S>oO2S>p!$1G,>p!s/$ZQ!$/O'=fQ!$-~<!,FZ4\O3S>qO3S>r!u1&!$/B3=hQ!$-n;!s\2!$-n,=jQ!$-K;!s\2!$-K,=lQ!$-$;!s\-!sS&nQ!$,];!sS,!$,]9>o!tJ$qQ!$,,'=tQ!$+b;!tJ5vQ!$+?;!tJ/!$+?-!x5$Q>eg02b?!#=d&=!$}f$f0Q3QQ>Kn0112N!#vn'B012WQ1bQ2D!{,$>Kg02c8Q!$5s'=~Q!,NQ0>1Q!,MK,>3Q!,Lq&f0O2i2a2H!#x[$a!+Bd$S>s!#|o+Q>4f1Q>r!#|j-!tQ$!#|d3!si$!#|]%!s+$!#|U%!s+$T!#{LGU!sLH!#|@c!tl$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#{dL2D!#{da!sg%!#{dB!s/$^f0O1n10212N12201021112W1112L!u-$N!s+$!#=F6!'N|:!#}4$4zO2S>t!'NX\>!'S$2!'N/4ei2b4E10!#}x$b!#}x&4}!#}x+!#^j&J!$4x%L!$4x+I!$4x&>uO3S>v!#~JQ>Q3l!'>z3>w!#~/-xO3S>yO3S>zO3S>{O3S>!&hB&6;Q!'7m10O3S>}!#S7-Q1GQ6@Q>u!'7h$>~!s4'!'7h2J!s<$aO4!#lE&>vQ5gQ>{!&_{+J!&_{/I!'7`$6DfuQ4`Q!'4o&!&\G:KQ!'4R%!&]C;J!'4>-!wU$!&]CBKQ!'481M!wa,J!wa'?0!%44$?!%7x$S?2O!&]k>?0!'48>!vD%g!vD1iQ>z!#t4]!#c%2>D!#c%%!s?%>C!#t@-!#c6E!#brC!#~C}>XQ!#}S3!#tyv!#\R1K!&ln&?3!#z6$?4Q?3!sI5CO3!&^ND!sP&2f2f6f<f>fZf[fkp+01h!#ub1!yR%!~i&!&|`/!&^L,>u!&|]'>u!&|],?5O3!yp4i!yp1lQ>y!~K&7:Q7;Q!~;5!~0,k!~08l!sx1oQ>x!~0@QQ7=fuQ4cQ!&wbBKQ!&wZBJ!&wZS!~0'?1!&wZD?0!&wZ>!ut%o!ut0!#6Y+!}e?!#x[-C!||e!&uQ-!|ZS!#x[/!#v_lQ>Sf0Q!|2%!{uIQ!{u$;!{s1!#sl3!{v5!&v/&!#t+%!{{0nO2Q?5!sB%!w}1>wO4eQ!&gC$>vO2!#tA8!sQ$!#tA+|O3O4S?6eQ?6Q!&g01KQ?0O3!sS&>wQ7^O3S?7!#tN0KQ?0Q?7O4S?8eQ?8Q!&er1N!$TI$?9!&er=N!$Sf$?:!$VJ1?;!sP6FO2S?<!$VM$?=!sG6JO2S?>!$VP$??!sG6OO2S?@!$VV$?A!sG6RO2S?B!$Q/$?C!sG6UO2S?D!$Q5$?E!sG52EO2S?F!&er$?G!%Z:$?HO2S?IO2S?!tq$KO2S?LO2S?MO2!&eg$?;Q?M!&eg$?=Q?L!&eg$??Q?K!&e\$?AQ?J!&e\$?CQ?IfG!s1$EQ?HfF!s1$G!&er%E!&er??!#Xj&!#>@$N!#>@+K!#>@'N!&er5!wi$Q6@Q?NQ!&eB4?<!sD,!&e24?>!sD-!&dz3?@!sD-!&dZ3?B!sD-!&d&3?D!sD-!&ck3?F!sD,!&ck>?OeQ?OeQ8>Q?N!v4%8CO3S?PeQ?PQ!#|`'!&Ob0!&,B'!%R9+!&IB1!sN'lQ!&JV1!sN2!&$'%!&JSL1oO!%SJ8!#~2X!$B,4!#B<&5Q6fO4f5!#B/O!$-{9jO6S?Q!#~?|!'JU+?R!#~?0!#z|p!s+$`Q!#wk?N!#B?'!$=O$Q?S!#wk=Af^fn!$,b$o!y5%@!y56OQ9aQ!&CG-!&C6-!&B}-!&>J-!&>9-!&>$<Q:5Q!&:X/!yv3!&7+0!&6s:!&6b`J!|K8:<Q!&3E6J!|P4!&,Z<O!&,W1Q!&,R'O!#5T+L!#5T'T!&,R$?!%fR%?U!&%j9?T!&,R$?!%fG%?V!sO>zO2S?!%f<%?W!sO>{O2S?!%f1%?X!&,R9?T!&,R$?!%e~%?YQ!&,R8?T!&,R$?Z!sO&Z!&,R9?T!&,R$?!%~u%?[!&,R9?T!&,R$?\!sO&\Q8!tI;84O2S?!&#>%?]!ul=86O2S?^!sO&^!&,%9?T!&,R$?!&#_%?_!sO>8O2S?`!sO&`!&,R9?T!&,R$?!&$$%?a!uC>:O2S?b!sO&b!sO=:PO2S?!&$I%?c!sO>RO2S?!+7v%?d!sO>TO2S?!&$j%?e!sO>VO2S?f!sO&f!sO>XO2S?!&%3%?g!sO>ZO2S?h!sO&h!sO>\O2S?i!sO&i!sO>!|k$j!sO&j!sO>`O2S?k!sO&k!sO>bO2S?l!sO&l!sO>dO2S?m!sO&m!sO>fO2S?n!sO&nQ!&+J`?oeQ?oeQ:iQ?TQ;!zX$peQ?pQ!%{j7N!%t=&?q!tO&q!%y$&?!-3-$!#`A$!s_7!%tB,?s!sd&s!sd+t!sd%S?u!sg<!%tJ$?v!sb&v!sb+w!sb'x!sb<!%tR$?y!sb&y!sb+z!sb'{!sb<!%tZ$?|!sb&|!sb+}!sb'~!sb<!%tb$@0!sb%@0!%{j&@1!sb&@!x%%S@3O2S@4O2S@5O2S@6O2Q!%yt$!#=L'f0O2Q?r!%yt,?uQ@6Q!%{e-!sM+t!sM/xQ@5Q!%{e-!sM+w!sM/{Q@4!sM&!%{`$!sM+z!sM/~Q@3Q!%{`-!sM+}!sM-!uO$!sM$!%{[$@1!%{[GQ;RQ6P!y}'@7!vW&7!%xoB6P!yx0@8!s_&8!s_G!yp%@9!sZ&9!sZG!yh%@!&+Z%@:!sZG!y`%@;!sZ&;!sZG!yX&!&,+%@<!%{<?@=eQ@=eQ;[Q5<Q;]O2S@>eQ@>Q7bQ!%y#'OQ6PQ8B!%pv&!%xu0!+iA$S@?O3S@@!%xp$@AO4S@B!%xp%!%xe/@?O!%xe-Q;hQ!%vR15O!%vR~!%vRI@?!%vRk!uh+!$A^3!%vR05O!%vR;6RO!%v?&6Q!sw,O2eQ;kQ6PQ@@!%v:'Q!%v5'@AO3Q!%v0'!x3$!%v''@AO3S@C!%v'$6PQ@C!%v'4@B!%v'$Q!%u~'!sj$2ZQ;qQ@AQ;rO3S@!x^$EeQ@E!$As2RQ;yQ!%t4,!%t[0;|Q!%t,$S@F!$AL%@Dp!';i$!$AL,O!$AL1P!$AL%!$AD~!$ADA`!s/'nQ!$A#O!%cC$@@!$A&&O3!$A7/BO9S@GQ?7!$A77!s@$O4S@HO!$A74RQ3lQ;yQ@FQ!%`K,Q<JQ@DO!$rc+8Q@H!$AHG:AQ<VQ@GO1S@I!$AH>@IO2!$AH&@J!#WQ%!%9j'Uf1O2S@KO3!$5a;QQ:AQ@G!%B\6S!x`&QQ2<O5S@L!#x~,!#XY$:AQ<_!tu&M!$3;&:A!s[%<b!s@&NO!$AyH;\Q!uc0!uF5V!%9B4!uC0R!sj$!uC8T!uC&R!tY$!u@4;\Q!u8,;\!sP%!u0:!%H?@U!t7&!-6\4@!s=,O!$2A:!%>y7!-6+ES@O!%Zc4V!#QH+S!#QH&@P!w'CX!yK%Q!w->TQ@P!w-:V!$MS,O5S@R!w14@P!w1-@P!sv&!w13!u?&<UQ@I!$Cb,!t}+<qQ<[!tq>U!sa$G!$Iw6!$Cm'U!tW-!$Io&!tW2Q>g!%X&-Y!vp,V!vp&Q@I!$C,,!tn,yQ<m!tn>XQ<l!tn0!$G'+!$C8'l!tn/!$G'%!tn3!tE3}Q<r!tE>YQ<p!tE0!$F|+!$CC&<p!tE/!$F|%!tE0Q>h!$BD$!tE+=5Q!%[l2Q!$Ev3!tE/!$Ev+!$BO&<{!tE/!$Ev%!tE1!$E\3!sx-!$E\,!$BO'0!sx-!$E\&!sx-Q>i!$AS-_!xR&a!xR,^!xR+G!$DZ6!$Aj'7!t7/!$DZ%!t7/!s`&!$DB+=!$@`%!%UL$O3S@S!$Ab2!sS/!t5&9!$Ab&!$Do,!%P='!t:1!}H-d!}H&b!#4?0!$B3&!s=%O!$B3/@SQ>lQ!$@{-!%O,'!$Da,!%Nk%!,,t&!u5$N!$AJ3!$FA+?!$FA2!$AJ5@!#6/3e!#6/Ui!#6/B!$Ap/!uH-!tB&!,0?-!$Ap3nQ!%LV7!,/|5S@TO2S@UO2S@V!$B5,@VQ!$B51!si%!,02%=gfo!$B?7>q!u:%S@W!%JB:f!,'O$=ifk!$B08!si+X!%I{:f!,#]$=kfg!$B=8!si+Y!%Ie:f!+|V$=mfc!$BJ8!si+Z!%Fe1f!+|x$=ofb!$BW8!s`+[!$BZ;@UQ!$BZ1!t&+RO2Q=uf_!$Bd8!t&+\!td5UO2Q=wf^!$Bq8!s`+]!$Bt5@TQ!$A=5q!$A=:S@^!#Ss+pB!$A@~!$A@~!$A@O!$?2;!+i>$zO2S@_!$?2\@_!$?2D!s/$b!$AF^n!u:8!$AI,rO2Q4sO2S@`!+mP\@`!uB3!+m#3ei2c3E9!$AM$c!$AM'v!$AM4F!#;:%H!#;:+E!#DX'aO3S@b!$AM6!$A2'!+Zo-@c!$A2,@dO3S@e!$@{:1l!#Vb1!$@x$@aQ5`!$6m$@a!$@u4F!s<$!$@u,@bQ5gQ@d!$5k+F!$5k/E!$@u'q!$@uFG!$@uCF!$@uSGQ!$@u1I!w1,F!w1+fQ5_O2!&N$$!$65>@f!$@o>!v>%g!v>0!w\,!$65I!+H^D!#|fD!$?i[?R!$65~!$?a3G!+<z&@!+}u$Q@g!$6RDG!$?I+8f;fVfWfgp+01d!$6R@E!$?J/!$6R2@a!$?O'@a!$?O+!$6_1!xO$@c!$6_+@b!$6_&!$5a+!sK$!$6Y'@eO3O4S@heQ@h!$6Y2GQ@f!$6Y'@cQ7]O3S@i!$6Y0GQ@fQ@iO4S@jeQ@jQ!$6Y1J!$6Y$@k!$6Y=J!$6Y$@l!$6Y1@m!sP6FO2S@n!$6Y$@o!sG6JO2S@p!$6Y$@q!sG6OO2S@r!$6Y$@s!sG6RO2S@t!$6Y$@u!sG6UO2S@v!$6Y$@w!sG52EO2S@x!$6Y$@y!#m%%zO2S@{O2S@|O2S@}O2S@~O2SA0O2!$6N$@mQA0!$6N$@oQ@~!$6N$@qQ@}!$6C$@sQ@|!$6C$@uQ@{fC!s1$wQ@zfB!s1$y!$6Y%A!$6Y?!wU$!#3|+J!#3|+G!#3|&A1!$6Y5@!'rm&A1!$6Y5@n!sD,!$6Y4@p!sD-!$6Y3@r!sD-!$6Y3@t!sD-!$6Y3@v!sD-!$6Y3@x!sD,!$6Y>A2eQA2eQ8>QA!$+#$!$6Y$A3eQA!$,9$!$6YG!$5H8!$6Y4!sN3!$6YTkO!$6Yi!s+%bf2!$6B&!'YGR!$6G9!#lA@!#z0$`O2SA4!+0a/O6!$6y|A!'H5&!$6v~!$6vFJ!#9T&A5!#9T$A5!$6v=>fZfj!$Hl$!s'$o!$6v~!$6vG!z;3!$6v~!$6v&FO!$6vMFO!$6vfK!#5q+H!#5q'6!$6v$A!#zm%A7!$369A6!$6v$A!#z]%A8!sO>zO2SA!#zR%A9!sO>{O2SA!#zG%A:!$6v9A6!$6v$A!#z<%A;!$6v9A6!$6v$A!#z1%A<!$6v9A6!$6v$A=!sO&=!$6v9A6!$6v$A>!sO&>!$-}9A6!$6v$A!'$v%A?!ul=86O2SA@!sO&@!$6M9A6!$6v$AA!sO&A!sO>8O2SA!'%]%AB!$6v9A6!$6v$A!'BU%AC!uC>:O2SA!'BU%AD!sO=:PO2SA!'&D%AE!sO>RO2SA!'BU%AF!sO>TO2SA!'BU%AG!sO>VO2SA!'''%AH!sO>XO2SA!'BU%AI!sO>ZO2SA!'BU%AJ!sO>\O2SA!'BU%AK!sO>!|k$!'BU%AL!sO>`O2SA!'BU%AM!sO>bO2SA!'BU%AN!sO>dO2SA!'BU%AO!sO>fO2SAP!sO&P!$6vaAQeQAQeQ:iQA6!$6v$AReQARQ!$6v7J!$/w&A!'CE%AS!$44&AT!$,U8!s_+!$/|,A!$Df%A!'+:&SAV!sd%SAW!sg<!$0+$A!$D#%A!''2&SAY!sb'Z!sb<!$04$A!$C@%A[!sb+\!sb']!sb<!$0<$A!$BY%A^!sb+_!sb'`!sb<!$0D$A!$Ar%Aa!$6v&Ab!sb'c!#Hs$A!xn$eO2SA!xO$gO!$6v0J!$52%AT!$52,AWQAgQ!$6v-!sM+V!sM/ZQAfQ!$6v-!sM+Y!sM/]QAeQ!$6v-!sM+\!sM/`QA!&~^$!$6v&!sM+_!sM/c!$6v0Ab!$6vK?0!y}+!$B4%Ah!$4QB?0!yx1!$BD%Ai!s_G!yp&!$BO%Aj!sZG!yh&!$BZ%Ak!sZG!y`&!$Be%Al!sZG!yX&!$Bp%Am!$6v?AneQAneQ;[Q>u!$6v$AoeQAoQ!$6v-KQ?0!$6v;11Q!,;W'ApO3SAq!$6{$ArO4SAs!$6{6ApO!$6{A1O!$6{~!$6{IAp!$6{k!uh+!$6{A1O!$6{;?2O!$6{&?!sw-!$6{%?0QAq!$6{5Ar!$6{-!x8$!$6{'ArO3SAt!$6{$?0QAt!$6{4As!$6{2!sj$!$6{$Ar!$6{$AuO4SAveQAv!$6{5!,Iv$!$6{+;}O3SAw!$2{%Aup!$db$!$6k,K!$6k1L!$6k~!$6kQf!$6kVAq!$6k9AO9SAxQ@i!$6k7!s@$O4SAyO!$6k:xQAw!$6k2Au!$6k/Ay!$6kG?TQ<VQAxO1SAz!$6k>AzO2!$6k&A{!#Wc%!#zS'Q!$4KAMQ?TQAx!$0C6O!x]&M!#}y0!$0@&?TQ<_!to&|!$##&?T!sX%<b!s@&}!$6eI5<Q!u]0!u@5R!u@BN!sj$!u@8P!u@&N!u@95<Q!u8,5<!sP%!u0:!%6/C@p!%5hA>f!%5O5!$5}-7x!v%CT!v%BP!sj$!v%8R!$Ag,!v%67x!v%-!+R$$P!v%5!tw&:AQAz!$5],!tw+<qQ!$=uD!tn-!$=[,!$5]&:A!tW-!$=S&!tW2Q@O!$5]$;SQAz!$5F,!tW,yQ!$9%D!tW/!$8g+!$5F&@P!tW-!$8g&!tW3!tE3}!$8UE!tE-!$8U,!$5F'U!tE-!$8U&!tE0!$8S$!tE/=5Q!&pe2Q!$8+3!tE/!$8++!$5F'l!tE/!$8+%!tE1!$7_3!sx/!$7_+!$5F&<p!sx/!$7_%!sx-!$7]$!sx+[Q<!zy0!$7:,!$5/&<{!sx/!$7:%!sx/!$0P%!$6z+!$5/&!&ht$O3SA~!$5/2!sS/!t5%=0!$5/-!$7O%!$5/D`!|o&^!|o1!$5/&!s=%O!$5//A~!$5/<!$7~+!$5/%!-B[&!u5$!$5/4!%WU+?!%WU2!$5/5:!#4h3a!#4h@!$5/7e!$5/O!uH-!tB&!-D~-!$5/J!-Dc5SB0O2SB1O2SB2!$5/,B2Q!$5/7b!$5/'kQ=YQ!$4m<b!$4m'gQ=[Q!$4S<b!$4S'cQ=]Q!$49<b!$49'_Q=_Q!$3w3b!$3w'^Q=aQ!$3]=B1Q!$3]7b!$3]'[Q=pQ!$3C3b!$3C'ZQ=rQ!$3%7B0Q>sQ!$2W~!$2W~!$2W^!$0C=!$2Z$!$0C'B3!$0C\B3!$0CD!s/$c!$2_]!#4I,E!#4I%C!#4I0!-6]0B!%ON<C!uHD!si-!,prDG!$PODei2d3E1!#NC$di2e3E1!xI%ei2f2E!#OY$fi2g3V!sL&gi2h3V!sL&hi2i2V!sL%ii2j6USTRM8!s6$ji2k!s6%!&O^$ki2l5UWIN!s5%li2m4UPB!s4%mi2n3US!s3%ni2o3US!sm%oi2p3Q1!'7}$pi2q3Q1!zb%q!z\7!vq%i2r2K!u\%ri2s3K2!sf%s!{]+0!{]9i2t3K2!s3%t!|2Ci2u2K9!s2$u!tZ=!sR'v2K8!s2$v!u-?w3HfP!sM$wi2x3Hf!~`%x!sZ+!u/<y3_H!u\%y!sSEz3_H!s3%z!sSC!s+$P!sL=i2{4Hcf'!wt${i2|5HPBL!s5%|i2}4Hsp!s4%}i2~3BLd!s3$~!s+$Mi303TD!s9$30!s9'13T!sL%3!y#%!#5b$~i323BLc!s?$2!sX,31i333T!s?&3i343CpbpB0134i355C594!uB$35!v7D365C5936!sU$6!xCD373C1!sS%7!sSE83C!tW&8!xq>391a!u@$9i3:3_H!{,$3:i3;2M!y0$3;!t9E<2M!yO$3<!sRCp!yH1!sL?z!sLHP!tlE=3Har!tm$=!sSE>3Hsc!sS$>!sS'!}G7213!}A%Pi3?3HD!w/%?!t-E@4HPB'!sT$@!sTEA3HS!sS%A!x2?B3H!{i%3Bi3C3HGR!sZ$Ci3D2MF!s2$D!t;EE3HAG!sS$E!sSEF3HRC!sS$F!sSEG2HB!sR$G!vr=i3H3HF!u<%Hi3I3P1!zJ%Ii3J3Hty!s3$Ji3K5Hstrm!s5$Ki3L2HD!s2$Li3M2HK!s2$Mi3N2H!up%Ni3O1X!s1$Oi3P1!s`%Pi3Q2m1!s2$Qi3R4regs!s4$Ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SLP : list (Z * expr) :=
  DRP ++ [(12, EAdd (EAdd (EVar 32) (ELit 340)) (EShl (EVar 46) 2)); (13, ESub (ELit 224) (EVar 46)); (14, EAdd (ELit 128) (EShl (EVar 46) 2))].

Lemma dstep : forall regs m1 m X (i : Z),
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  0 <= i < 224 -> 0 <= arr_get (ds_dyn_ltree_fc X) (32 + i) < 65536 ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) -> getr regs 14 = zw (128 + 4 * i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word) m s6u_rom)
           (mkst R (if negb (arr_get (ds_dyn_ltree_fc X) (32 + i) =? 0) then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word)
                    else if i + 1 =? 224 then ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (arr_get (ds_dyn_ltree_fc X) (32 + i) = 0 ->
        getr R 15 = zw 0 /\ getr R 12 = zw (S + 340 + 4 * (i + 1)) /\ getr R 13 = zw (224 - (i + 1)) /\ getr R 14 = zw (128 + 4 * (i + 1)))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X i HF HK HD Hstrm Hi Hv P12 P13 P14. open_fi HF. kd HK. drd HD. open_ubt HUB.
  assert (Ev : pb (ds_dyn_ltree_fc X) (32 + i) = arr_get (ds_dyn_ltree_fc X) (32 + i)) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb].
  - destruct (Z.eqb_spec (i + 1) 224) as [Ei|Ei].
    + run_open dC 20%nat [false; false; false] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "DS1" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
    + run_open dC 20%nat [false; false; true] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "DS2" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
  - run_open dC 20%nat [false; true] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
        [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "DS3" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros E'; exfalso; exact (E E') | fr_weak Hfr].
  all: match goal with |- ?g => idtac "DSLEFT" g end.
Qed.

Lemma dloop : forall k (i : Z) regs m1 m X,
  i + Z.of_nat k = 224 -> (1 <= k)%nat -> 0 <= i ->
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) -> getr regs 14 = zw (128 + 4 * i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word) m s6u_rom)
           (mkst R (if anynz X (32 + i) k then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (anynz X (32 + i) k = false -> getr R 15 = zw 0)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  induction k as [|k IH]; intros i regs m1 m X Hik Hk Hi0 HF HK HD Hstrm Hty P12 P13 P14; [lia|].
  destruct (dstep regs m1 m X i HF HK HD Hstrm ltac:(lia) (Hty (32 + i) ltac:(lia)) P12 P13 P14) as (R1 & Hms1 & HK1 & HD1 & HZ1 & Hfr1).
  cbn [anynz]. destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb orb] in Hms1 |- *.
  - destruct (HZ1 E) as (Q15 & Q12 & Q13 & Q14).
    destruct k as [|k'].
    + replace (i + 1 =? 224) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [anynz].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros _; exact Q15 | exact Hfr1].
    + replace (i + 1 =? 224) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (i + 1) R1 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 HD1 Hstrm Hty Q12 Q13 Q14) as (R2 & Hms2 & HK2 & HD2 & HZ2 & Hfr2).
      replace (32 + (i + 1)) with (32 + i + 1) in Hms2, HZ2 by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HD2|].
      split; [exact HZ2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros X0; discriminate | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma BR_set_strm : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof using . intros m X c H. destruct X. exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition DPOST (m : word -> option byte) (X : deflate_state) (v : Z) (R : bvmap 5 word) (regs : bvmap 5 word) (m' : word -> option byte) : Prop :=
  FI m' m' (set_strm X (cset_data_type (ds_strm X) v))
  /\ (forall a w v0, cell s6u_segs m a w v0 -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v0)
  /\ cell s6u_segs m' (p_strm p + 88) 4 v
  /\ KR R
  /\ (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r).

Lemma dstore_fin : forall m1 m X v R regs,
  FI m1 m X -> 0 <= v < 2 ^ 32 -> KR R ->
  (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r) ->
  DPOST m X v R regs (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)).
Proof using HLb HPBL Hsp.
  intros m1 m X v R regs HF Hv HK Hfr. open_fi HF.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME6u, dsl_SIZE in HaS, HaP, Hasp.
  unfold DPOST. split.
  - split.
    { apply BR_set_strm. apply (BR_st_other _ _ _ _ F mem0 S p PBL HLb); [exact HB | lia | rewrite length_Z_to_le_bytes; cbn; lia
        | rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; exact HFs]. }
    split.
    { apply (trees_rod_clear_wr R6u _ _ HRC). apply wr_ok_wbytes; [apply wr_ok_refl | | lia | rewrite length_Z_to_le_bytes; cbn; lia].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply HGR. apply Hmst. lia. }
    split; [apply agree_out_refl|].
    split; [intros x Hx; apply wbytes_grows; apply MF; exact Hx|].
    intros x Hx. apply wbytes_grows. apply HGR. exact Hx.
  - split.
    { intros a w v0 Hc Ha1 Ha2. apply cell_write_other; [exact Hc | lia | cbn; lia | lia | |];
        rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia. }
    split; [apply cell_write_same; [lia | cbn; lia]|].
    split; [exact HK | exact Hfr].
Qed.

Lemma d_li1 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) m s6u_rom)
    /\ KR R /\ DR R /\ getr R 15 = zw 1
    /\ (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK HD Hstrm. open_fi HF. kd HK. drd HD.
  run_open dC 8%nat NoDirs NoReads DRP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma dstore : forall regs m1 m X v,
  FI m1 m X -> KR regs -> DR regs -> getr regs 15 = zw v -> 0 <= v < 2 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m' s6u_rom) /\ DPOST m X v R regs m'.
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X v HF HK HD P15 Hv. pose proof HF as HF0. open_fi HF. kd HK. drd HD. open_ubt HUB.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME6u, dsl_SIZE in HaS, HaP, Hasp.
  assert (MSt : forall x, p_strm p + 88 <= bv_unsigned x < p_strm p + 92 -> m x <> None) by (intros x Hx; apply HGR; apply Hmst; lia).
  run_open dC 8%nat NoDirs NoReads (DRP ++ [(15, EVar 46)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; v] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- ?g => idtac "DSTORE" g end.
  exists R, (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)). split; [exact Hms|].
  apply (dstore_fin m1 m X v R regs HF0 ltac:(lia)); [kregs HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dt_st (X : deflate_state) : deflate_state :=
  if cs_data_type (ds_strm X) =? 2 then set_strm X (cset_data_type (ds_strm X) (detect_data_type X)) else X.

Lemma dt_st_data_type : forall X,
  cs_data_type (ds_strm (dt_st X)) = (if cs_data_type (ds_strm X) =? 2 then detect_data_type X else cs_data_type (ds_strm X)).
Proof using . intros X. unfold dt_st. destruct (_ =? 2); [|reflexivity]. destruct X as [st]; cbn. destruct st; reflexivity. Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Lemma dt_phase : forall regs m1 m X,
  FI m1 m X -> KR regs ->
  cell s6u_segs m (p_strm p + 88) 4 (cs_data_type (ds_strm X)) -> - 2 ^ 31 <= cs_data_type (ds_strm X) < 2 ^ 31 ->
  (cs_data_type (ds_strm X) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) k < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m' s6u_rom)
    /\ FI m' m' (dt_st X)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ cell s6u_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (dt_st X)))
    /\ KR R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X HF HK Cdt Hdt Hty.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & _).
  assert (Hstrm : 0 <= p_strm p < 2 ^ 64) by lia.
  rewrite dt_st_data_type. unfold dt_st.
  destruct (d0_blk regs m1 m X _ HF HK Cdt Hdt) as (R0 & Hms0 & HK0 & HQ10 & HS0 & Hfr0).
  destruct (Z.eqb_spec (cs_data_type (ds_strm X)) 2) as [Cd|Cd].
  2:{ exists R0, m. split; [exact Hms0|]. split; [exact (FI_self _ _ _ _ _ _ _ m1 m X HF)|].
      split; [intros; assumption|]. split; [exact Cdt|]. split; [exact HK0|]. fr_weak Hfr0. }
  specialize (Hty Cd). destruct (HS0 Cd) as (HD0 & Q12 & Q13 & Q14 & Q15). rewrite detect_data_type_eq.
  destruct (mloop 32%nat 0 R0 m1 m X DMASK ltac:(lia) ltac:(lia) ltac:(lia) HF HK0 HD0 Hstrm ltac:(unfold DMASK; lia) Hty Q12 Q13 Q14 Q15)
    as (R1 & Hms1 & HK1 & HD1 & HZ1 & HC1 & Hfr1).
  destruct (detect_loop1 32 X 0 DMASK) as [r|].
  - (* [comment removed for export] *)
    destruct (dstore R1 m1 m X 0 HF HK1 HD1 (HZ1 r eq_refl) ltac:(lia)) as (R2 & m2 & Hms2 & (HF2 & HC2 & Cd2 & HK2 & Hfr2)).
    exists R2, m2. split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
    split; [exact HF2|]. split; [exact HC2|]. split; [exact Cd2|]. split; [exact HK2|].
    intros r' Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (probes_blk R1 m1 m X HF HK1 HD1 Hstrm Hty (HC1 eq_refl)) as (R2 & Hms2 & HK2 & HD2 & HS2 & Hfr2).
    destruct (dt2 X).
    + destruct (d_li1 R2 m1 m X HF HK2 HD2 Hstrm) as (R3 & Hms3 & HK3 & HD3 & Z3 & Hfr3).
      destruct (dstore R3 m1 m X 1 HF HK3 HD3 Z3 ltac:(lia)) as (R4 & m4 & Hms4 & (HF4 & HC4 & Cd4 & HK4 & Hfr4)).
      exists R4, m4. split.
      { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
        eapply msteps_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HF4|]. split; [exact HC4|]. split; [exact Cd4|]. split; [exact HK4|].
      intros r' Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + destruct (HS2 eq_refl) as (P12 & P13 & P14).
      destruct (dloop 224%nat 0 R2 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK2 HD2 Hstrm Hty P12 P13 P14) as (R3 & Hms3 & HK3 & HD3 & Z3 & Hfr3).
      replace (32 + 0) with 32 in Hms3, Z3 by lia.
      destruct (anynz X 32 224).
      * destruct (d_li1 R3 m1 m X HF HK3 HD3 Hstrm) as (R4 & Hms4 & HK4 & HD4 & Z4 & Hfr4).
        destruct (dstore R4 m1 m X 1 HF HK4 HD4 Z4 ltac:(lia)) as (R5 & m5 & Hms5 & (HF5 & HC5 & Cd5 & HK5 & Hfr5)).
        exists R5, m5. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HF5|]. split; [exact HC5|]. split; [exact Cd5|]. split; [exact HK5|].
        intros r' Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * destruct (dstore R3 m1 m X 0 HF HK3 HD3 (Z3 eq_refl) ltac:(lia)) as (R4 & m4 & Hms4 & (HF4 & HC4 & Cd4 & HK4 & Hfr4)).
        exists R4, m4. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HF4|]. split; [exact HC4|]. split; [exact Cd4|]. split; [exact HK4|].
        intros r' Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
