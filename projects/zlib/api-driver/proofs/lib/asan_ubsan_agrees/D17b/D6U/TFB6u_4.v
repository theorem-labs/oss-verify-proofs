                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2 TFB6u_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_4 () := KReplay.lz_vm "#$DGI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t=G1!t=,4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tV25Logic2or!s@:3and!s[;eq00K!x?D1!x?>Z!wr/!t%-4True01C!t'@4BvWfC!vS[4D17b3D6U7TFB6u_12FI!ssnKRC<!ssj43FXG4Walk3KR3C8!y<[PropExec4getrC9!smZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z2le!xi@1!s`>t!sB<3pow!zM:x00I!v<[6CatSim6msteps00!xye6Segs6u8s6u_segs!x#fmkst!tgl7s6u_rom!w0=add!#4d;4bool00!y]_9!y]%Tac6reg_inK!t;<list!#313!sF31K!t{A2!t{_7BitsLib2BR!wHe:TreesRod6uAtrees_rod_clear6u!tt_6MemRel9!s7$_out!#5$l3GFB!tif6mapped!z3=subC!#:#7notK!#<2B!xQh3BRH!sn_8DSLayout8dsl_SIZE!sth=p_pending_buf!wQf;sub_franges!vVg6BR!z1$!ucg;dsl_scalars!swh:dsl_arraysC!#BFj9TreeM!s0$tree_len!t{i9dsl!x[$A!w^g8BR_cells!yJf4cell!}=<3na!#7M>!sE$1C!#Few:ds!|,'!t/y9ds_bi!}1$!t-x;!t-%valid!wof5!x`%!tyk6ZIface7arr_get!uyy>!x2,!#59b7!}Q$em9!~Q%_fcK!u%x7!~W$id!{=n!#3\+4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#B';>pow_pos_nonnegI!#Sq<0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uV$!#V03!#Hz20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKin!#Lq=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#Mg>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#[V72eq!#OEC1!t:A=!t:0C!yw<4find!#KH78eq_ind_r!#4<x?ds_dyn_l!#4D%!t4~yn_d!t4~te=ds_bl_!t2c!#Q;,rApi6u;TFB_FRAME6u!#T5j!t#$:call_fram!#]J,5Lists7ListDef6Forall01I!#B|^!#XB$8sidecond!#Y8`!st+c_deno!#N9_!#Z++3mkEC!#I:;app!t5i6NoVa!#Ey]!#WH4tfF!uxjF0'!w^f9scs!w_o=!z@%_of_rev!#6#73and01!t=_!#f[-edK!spi4e!#:8$!sto3!stp1!wii7pins_ok!#>s<prod00I!u2o0K!t<A1C!#5%93nth!#B'E8!sJF5!#?9H3!sqF!#@rE7!t<I!tc7!#F0:2!syD5Psatz06!sOK2!tLN!#Bp6!#Fp+3!sD@!xM-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#J=;;le_preorder!{[<:comparison!zk>!sL/!#FCE4!#5<jvv!~Zi8vb_goals!u~<3nat!#sa]!#BQ2;LmatchModel8pb_range!#Es~!#Es&fc!#De~!#De$!t2n8TreesTab>bl_!zh$_bound!yWj3vf!#94i8f!yX&!sujrg!zO&!#@Zd6region!#x@j;symex!#OX$!$%_u2gC!#E{kDirsK!#D;fym!$0R%!#J`f6sentry!#?0`!ti5!#KUf3run!y<j!uZ$!ti%!#KX;6length!$75=N00!$2h@;bv_unsigned!sPA5bv_eq!vCf7regs_ok!sqf6s_reg!#3:i7changed!stjsr_pi!#ul`!u\&5sr_!#p$a!vM&inv!w?i4s_pc!snf9mem!#P6d!vF+_log!#_+9x!#D[-!#]q1tra!woh6s!#s%$3!|V%7tactics<f_equal_hel!#V@i:!$2U$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv.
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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition gC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.FBv [] [EVar 50%nat] [AddrU.f_build_tree; AddrU.f_scan_tree] [].

(* [comment removed for export] *)
Definition KR3 (R : bvmap 5 word) : Prop := getr R 18 = zw len /\ getr R 19 = zw bufp.
Definition K3P : list (Z * expr) := KPN ++ [(18, EVar 38); (19, EVar 39)].

(* [comment removed for export] *)
Lemma g_blk : forall (pc : word) (off : Z) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) /\ off = 857 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x110))) \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) /\ off = 881 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x11c)))
  \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) /\ off = 905 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x148))) ->
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! AddrU.f_build_tree) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2047 + off) /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TFB6u_4 ()) [] "#,v=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q1;g002YQ!s}$3ES1<!st$!sl&=O1S1>Q1:O2S1?Q!s^$3jS1@Q10Q11Q15!sN%AO1S1BpB1!tx$CQ1Cg004Lg0062S1Dg006LS1Eg006gS1FQ1:f6g007AS1GQ19g007dS1H!uH1<!s/-<!s;42Q!tl%IO1S1JO1S1KO1!s$'S1LO1S1M!s2%N!s?/Og008BS1Pg008^S1QQ19Q1OO2dO3Q1:eO3Q1EQ1FQ1;f5Q1H!tV7!s++3!s|'RO1S1SO1S1T!s7%U!s@'VO3!st&4Q!uX,!sq%!tg0WO3O2O2Q1D!tO':f6Q!v>$Q1WQ1PQ!tz&W!tzG!t2+R!t2,!t6%X!t_8!uL/M!sY3Y!ti'!tf4!sf5!s/%L!s_%Z!sn1[!u<-[!w8J!uE2!zW&\!tq1O1S1]!w/;!s+%!tY2^!uI%O2O2g009AS1_p,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g00:NS1`!sI%2spp,4lastf5O4g00;[S1af6O1!vQ+g00=2S1bf7!vY$>!tq'<Q!}a%cO1S1dO1S1eQ1PO3S1f!th$>9S1gp,3lenO1!uX&:Q!sn2<Q!sf%hO1S1i!sf&jO2Q1gp,4bufp!sb%Eg00?CS1kg00?_S1l!sD'2S1mg00@=S1n!s:&g00@YS1o!tw'!w?&p!s6$8O1S1qO2S1rO2S1sO2S1tg00A6S1uQ1?!s%$Eg00APS1vg00BYS1wg00CkS1xp,2fxf:f=f8g00E2S1yO5Q!s>'0!yr4!}'2<!y11<Q1J!x|3!xZ1z!v0&{f8Q1yO5!z/&!x'50O4S1|!sC$af0!x+-Q1b!tf&!w7%IO1!sz&}!w+&1SO1O3S1~!sZ<<!#4_$20!sb'21O2S22Q1gg00FCS23Q23p,1S!sU'!s%8\O1S24!uO$25!u^026O2S27f<O2!x]&!tW93!tO+8O2S29Q1gf;!sX%0Q1>O1S2:Q1Fg00F`S2;g00G@S2<f0g00HMS2=Q2:Q28Q!s/%1}!s/&21g00HmS2>Q2:O1O3O3O3S2?!{,$IMS2@O3S2A!tb,2f!uw$BQ1bf<f1O2O3!#98$i201rpB1120!}Z'O2O2i211RpB0121O2!sP%f0!su,9Q1f!wS&!|<5:Q!{v7tf7Q!~VJ;f:f9O:!{<%ImS2CQ1w!#5V0!#4^1!s;2S!wr1DO1S2EO!zh12F!sx7<Q!sO5G!tI:<Q2D!sR1O1S2H!uY0!uS/f;f:O;!uL%K4S2If;!{]$g00LSS2Jg00M`!v-6O4S2Kf<f;!#3]&NnS2Lf;g00P8S2MQ2M!sN$Q1qO2S2N!t}75O1S2O!tx-2S2P!sO7IO1S2QO1S2!#:k'S2SO3!#6U$PUS2T!xX$B!x,%f0O1g00PnS2UQ1AO1S2VO3O1S2WQ!sP'f=f1O1Q!s?%!z4'21x!z4$!z-&Q!#4y,Q1v!x^$!#4R%?fBf=Q!#4e2{!s:&!}2&!#3O2!~y-!~T$Q23Q27fA!}e3!}H%@!s;$2:Q!|A+!|8%A!|8/!|35!|-'f0Q!za%2FQ2GQ!xq?=f<!xq$Q2If>!tz%2JQ2Kf?f>!tf%2Lf>Q2PQ!w;&Q!vg/@!vg4!vb1!s}$?!s}/@f?!s}+?!s};A!s}>!w_>CfFfA!w_6A!w_VE!w_9D!w_:E!w_MIfA!v//CfB!v/+B!v/;D!v/@!sq'DfC!sq+C!sq;E!sq<!vx>GfJfE!vx6E!vxVI!vx9H!vx:I!vxM!u{$FfE!u{+F!u{;H!u{>!s`$G!s`;I!s`:!v[>KfNfI!v[6I!v[VM!v[9L!v[:M!v[MLfI!uj;L!uj:p,3HLbg00QP!#3g$!#3`-O4!ts$EQ1kQ1lp,1SO2S2XQ1k!#@w%g00RXS2YO2S2ZQ1oQ!#E5$25O1S2[O2S2\O2O2S2]!so/g00SfS2^p,1p!#9+$_!sy%Q!s:'!tM&2S2`Q2\O2S2aO2S2b!si$D!sS$Z!sS+O2!s7$`!tn%O2S2c!#:q$U9S2dp,1F!#Bu-K!t@%e!s3$!tv$f!z&&!sQ4!#=]3!s2+20!#:b$gO1S2h!#:p&i!#;O-jQ1p!t#A<Q!sX1k!sB$4O1S2lO3!s]+!v11!#Lc%S2mO2S2nO2S2o!zv>PfSfN!zv6N!zvVR!zv9Q!zv:R!zvM]Q2o!vH$bQ2n!uD>TfWfR!uD6R!uDVV!uD9U!uD:V!uDM!u;%EQ2cQ2m!uD>Xf[fV!uD6V!uDVZ!uD9Y!uD:Z!uDMcQ2mg00VH!#?rHXfWfJO<!}7%WSS2p!s^/fX!sU'fWO8!sK%XdS2qQ1w!sB%fWO4!s>%Z4S2rfW!#FL&[QS2s!sM'p!sM&Q2J!tY-fX!#9+'!sr$Q2Y!s7,!|W4!v+$!#EN'!sg%0!#5z'S2t!#6;+Z!#AY?!s$'!t8$!ue1Y!ue+X!ue$Q!u`%!s=$fX!u9&rfX!#?3%s!sC'p!sC+!uV0!uE,Y!uV3Y!uV9!u;-[!u;F!zl>]f`f[!zl6[!zlV_!zl9^!zl:_!zlM!wE1[!wE+Z!wE/\!wE$[!wE+[!wE/\!sV$[!wE7\!w4+\!wE3\!wED^!wEH!tq']!tq$\!tq+\!tq/]!tq$\!tq7]!t`+]!tq3]!tqD_!tqD!y6>afdf_!y66_!y6Vc!y69b!y6:c!y6M!v{$_!v{$^!v{+_!v{/`!v{$_!v{7`!vj+`!v{3`!v{Db!v{F!t\$`!t\/a!t\$`!t\7a!tK+a!t\3a!t\Dc!t\B!xW>efhfc!xW6c!xWVg!xW9f!xW:g!xWMrfb!vf/d!vf$c!vf7d!vU+d!vf3d!vfDf!vfD!tP'e!tP$d!tP7e!t?+e!tP3e!tPDg!#TmA!x6<iflfg!x66g!x6Vk!x69j!x6:k!x6M!vZ$g!vZ$f!vZ7h!vI+h!vZ3h!vZDj!#XID!t;0i!t&+i!t;3i!t;Dk!#X_Xmfpfk!wm6k!wmVo!wm9n!wm:o!#TeM!vE/k!v4+l!vE3l!vEDn!#XuBLfm!s|3m!s|Do!#Y$Vqftfo!wA6o!wAVs!wA9r!wA:s!#UKNo!v-3p!v-Dr!#Y3Bq!siDs!#Y<Tufxfs!vo6s!voVw!vo9v!vo:w!voOs!usDv!us:g00\`!#M@Huftfg!#M@&]mS2uQ1wfuQ2eg00_5S2vQ!s%7g00_TS2w!#Vq$xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~g00`3S30ftO1O5!xI$!t4'!#W4+6O1O2S31Q2~!un+!sS2jQ2xg00aTS32!sr6kQ2zg00c4S33!sE%g00dVS34!sG&!s|&!#tl'2vQ2w!v|'g00e_S35!$-I$g7S36!sk$2O7O!#71-!t<$vQ2eQ2~Q30fu!tV1vQ!u9=v!u9%Q32!s\5!u4$Q33!s@&!u&%v!u&BQ!t}$Q36!s\$!tx+!{b>zf}fx!{b6x!{bV|!{b9{!{b:|!{bM!v2$x!w&,w!vL1y!w&>y!w&,x!s@4!w&'x!w&-y!w&Lx!w&1!s~'z!t\>z!t\,y!s@4!t\'y!t\-z!t\Ly!t\,!x^>~p+01Bf|!xa6|!xaUp+01!#sn8p+01!#sq9!s[$!xjR|!vr>}!vr,|!s@4!vr'|!vr-}!vrL|!vr/!s|'~!t>,}!t>1~!t>,}!t>-~!t>L}!t>'!x0=p+01Cp+01F!vf$!x65!s=,!x9TE!x9<D!x9=E!x9Q!tm%!v`'!y='!vc,!z^$!vf+!yw%!vi+!sC&!vlI!sb'!vo&!t--C!t-0B!t-1C!t-OB!t-%!wuAGp+01J!vJ$!wu9E!wuYI!wu<H!wu=I!wuUE!vM0D!vM1F!vMOE!vM%g00h\S37!si&Gp,1S!sr$g00ijS38fVO6!t1,G!#r5+kJS39Q38!#>Z$:Q2l!#>A$lbS3;!s>$Q!#=H&n;S3<!tp%38!uS$7g00oYS3=!s~&H!tF'GQ38fW!tA/HQ23Q3:Q1pO2!t3%Q!t-210gS3>!sd'!t-%Q!t%+I!t%'Hg012ES3?fX!t-/I!x4$!#@{$39Q3?!#s6$!t<1?!t<'Q!t7%HQ3?!t7'!vZ'J!t7'Ig013eS3@fY!t7/J!t4/@!vU%A!t2-@!t2,!vK$IQ3@!uC3K!t2'JQ3@fZ!t,/K!vF$A!u03@!u02J!s|+g015ES3BQ1pQ2[O2S3CQ1nQ1l!si$S3D!#w2$!sB$!s?&2\O2!zm+000S3!#wW%!sY&Fg015mS3Gg016IS3H!t&%f1O3pB0000i232Ha!{@$3S3IQ3FQ3G!t6'!t'/!sF$JQ!tl%1HQ17O1S3KO2S3LQ!ti+3K!ti+!#yQ$!sH%M!tt3N!t7&!t_%3K!t_,!tY'O!tY0!sh0!sF$P!tY'qO2S3Q!tQ,1q!tQ,r!tF3R!tF01q!tF5S!tF0!sh0!sF$TQ1;Q2>g016mS3UO1g017YS3VQ!s3&89S3WQ1;f!yf$Xg018WS3YQ1;!sE$95S3Zg019YS3[!s;':DS3\g01:cS3]Q3]g01;CS3^g01;cS3_!|d%<NS3`!s1%=1S3aQ1;Q13O2S3bg01=TS3c!s9$HQ1UO1S3dO2O3g01>7S3eQ!sa$!s+'bQ!sR,!#zy$T!#{Y%3fO2O3!sE'!y[$gO3O4g01>^S3h!ze$?>Q!u3&Q3^O2S3ig01?`f0f2g01@RS3jQ2;g01@lS3kO2S3lQ1F!s9%ALf0f2O2Q3kO3dg01B8!t9$lf1O3O4S3mi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x0$7!sr$F!wk$3f0Q3dO2!#3V$f0Q3f!#3O%O3!x=$7f0p,1SO1i287__arith!sz$8i297__sat20!s7$9i2:!s7&1!s7$:i2;!s7&2!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>!tw+!#44$dO2S3n!#5T-!t~'S3o!x8$BWS3p!x/$o!s+$!#3q&Nf0!#3h%1!$NI'!$ET&!$=E/1S3q!#7L'C5S3rp+01M!#9q$i2?1z!vd$?f4Q3nf0!#4}-MQ3n!#4u&!sj&Q!se%L!#>#%3CQ3EQ3IQ3JQ3LQ3NQ3OQ3PQ3QQ3RQ3SQ!|K'!|9$Q!|A&Q3XQ!|,&Q3Z!yn,\Q!{q$Q3^Q!{g$!zy:!$Jx4hO1S3s!ug,t!s/'u!{@%!{qC!sW,v!sW%!{f$Q3hO7Q3iQ3m!zV%!zJ%!zA%!z99u!z9/v!z9:!z-%!y{%!yp%!ye%!yZ%!yO%!yD8uO2S3w!yD/!t1'S3xO3Q!y?&x!y?0P!y?5!$K_$O1S3y!y0+D[S3zp+01O!xI%!y'&5Q3w!y'1OQ3w!y''!se&Q!s`%N!y'~!y'G!s%-!$EY,3{!s/'|!x{J!sW+}!x{a|!x{/}!x{s|O2S3~!x{/!t1'S40!x{+40!x{0R!x{/3sO1S4!#CI+FAS42p+01Q!xq3~!xq1QQ3~!sm&!se'Q!s`%P!s`&,3HspQ1EQ1kg01GeS43!$KW$2S44Q1k!$K<$2\O2S45O2S46p,4HPBL!#=]$!#`_%2p,3Hcfg01I;!#`1$!$O^&!#a11!su%43O7Q1EQ46Q1!$77+M!sC+2S47Q43O3S4!$#N$L!sw%Q!s=+9!u%$!$9q&47O2!tz'p!$9m&4:!sG'`!sG0!#T:+!sL$;O2S4<O2S4=O2S4>!#M%@Yp+01\p+01W!#M%8W!#M%X[!#M%;Z!#M%<[!#M%K46Q4>!w8$8Q4=!uYA]p+01`!t-$!uY9[!uYY_!uY<^!uY=!$-&L!uP&EQ49Q4<!uYAap+01d!t-$!uY9_!uYYc!uY<b!uY=!$&ML!uP&EQ4:Q4;!uYAep+01h!t-$!uY9c!uYYg!uY<f!uY=!$#OL!uP&!t''!se&!$_S%2f!$_N$4?O2!$a[,!sU;1H!$fE$4@!s]&A!s]&4last!s`CJO1S4B!s`&CO!u|&p,!$Ec2!$E`&!$EN$S4!$[u,S4EO2O1S4F!t9@2QO1S4G!t9&H!t9&7O1S4IO3!s\9p!sT&J!sT&NO1S4K!$Ee&!y1Aip+01l!su&!y17g!y1Yk!y1<j!y1=!$$JIp+01a!v%0iQ!xuBjQ!x_EjQ!xI$!wg7jQ!wQ$!wI4jQ!w;$!w3/!s_1k!tFFk!tF=k!tF:k!tF1!xQAmp+020!s]%!xQ8k!xQYo!xQ<n!xQ=!$%-L!uf/m!veFn!ve=n!ve:n!ve3!s]1o!sx=o!sx:o!sx/!w]@21p+024!s[%!w]8o!w]X23!w];22!w]<23!w]W21!v?<22!v?922!v?1!s[13!s[:3!s[,!vrA5p+028!sY%!vr7!s=&!vrT7!vr<6!vr=7!vrX5!uz:6!uz/!%$T+p+02:!$w{&O!#8W%L!ty,;p+029Q!%%`+!v@$Q!%%G6!sq0W!sq&M!sq5X!sq2!%$O2!sn0[!sn&N!sn5]!sn2^!#:PG29p+02<!w#$!xR97!xRY;!xR<:!xR=;!#:PK23!v?0;Q!wl4:!wl29!wl-!s`-<!s`5;!s`2:!s`&!vgA!sQ$>!t8&!vg79!vgY=!vg<<!vg==!vgIS4O!|>'!u4$!v&%3pQ1:Q4L!|<$!v6-?!v6$S4P!s9,>!v9$S4Q!v<C?f!w|$=!v99!s=%S4R!v<T!$#P;2!$#P<2!$#P?S4S!z$-!sI$i2@2pc!s:$@!v00>!y@2=!y@+EQ4PQ4Q!v3BQ4L!v4-!uu$!tL/!wb&!t%$A!t9%!#Ww$1V!#Y]'p+02B!tE$!t:AC!t:&!#~\8!s=&O3S4T!wHNf2!wE%S4U!wH6!#~_<2!#~_5S4V!~J8!wH&A3off!s;$A!v30W!v3,W!s+$!u{-!uBPQ1VO2S4WO1S4XO3S4Y!uI2f1!ua%ZQ!tx9i2B3ra'!s5$Bg01JSS4[g01K4S4\g01LBS4]!#\'$2?g01MNS4^!u<$g01NXQ1;Q2=Q1;!#Zy$=!s6$!#|5&!s5%1l!s/;!#CO%!s3'3len!s?+bufp!sv'NQ2>Q1;O!%-q%!s$/S4_g01O5S4`O3S4ag01PBS4!wu$>O1g01QPS4cO4S4dO3O2g01RZS4e!uH'Q4dQ2>Q4\O1O4S4feQ4fg01SgS4gQ4\Q!ur+@Q!um%BQ4aQ!t-%?O1Q!t%%hO3!sl'f0O4Q!t-+@Q4h!t-/ieQ4ig01U;S4j!wm&!yr%CQ4?O2S4k!#L/<2CQ4AO2S4l!#G'0S4m!sP6CO2S4nQ4FO3S4o!sG6HO2S4pQ4IO3S4q!sG6JO2S4rQ4KO3S4s!sG51fO2S4tQ!%2/-S4u!sO6jO2S4vQ!%2;/S4wQ3GO2S4xO2S4yO2S4zO2S4{O2S4|O2fIQ4jQ4mQ4|fE!s1$oQ4{fA!s1$qQ4zf=!s1$sQ4yf<!s1$uQ4!#>]$!s4$wQ3Gp!#?=$PO4!s$/!tq,!w6$g01UVS4}!xQ&C!xQ,@!xQ+~g01V`S50Q!$C~9!s%U~O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5!$0A3!yl$Q4}Q4~Q!u\5!s[%JO1S5KO1S5LO1S5MO1S5NO1S5O!st4n!st+g01WnS5PQ5Ig01Y<S5QQ4EO1O2S5!$ta34p!tT-PQ5IQ5QQ2!$G$$5S!sT4r!u&9!tc%TO1S5UO1S5VO1S5W!sd4t!sd0!sV%X!sL4v!sL1!sw$Y!sL&3G!#6R-O2S5ZeQ5Zeg01ZJS5[Q4~!yh%2=g01[XS5\!#kw$\8S5]O2S5^g01]FS5_Q1;Q5]Q2fQ5IO4Q2=Q5^Q!s=+4@Q5O!s=6BQ5R!s=6GQ5S!s=51pQ5W!s=6eQ5X!s=6iQ5YO4Q2>Q5^!#6z2S5`O3S5aeQ5aQ4jQ1EQ2XQ1n!#^M4!s%~!s%j8!#`/+!#`9,5b!s=7!sI1c!sIC!s$AS5dO1S5eO2S5fO2S5g!z5$EQ2_Q1n!#<6+!sH%hO2S5i!sH&!$-o%lO2S5j!$/g%!sM%kO2S5l!sM&!sB+1HQ2OO1S5mO2S5nO2S5o!sJ65bO1S5pO2S5qO2S5r!t=/!#9i&2S5s!xY$!#=T$1!sU$!s=$u!sU13le!t8$v!sT$3len!t2$cO1S5wO2S5xO2S5y!s['mQ!%LJ'!yY&5d!vE%zO2S5{O2S5|!uv02NO2S5}!vK$N!uv&~O2S60!sM/g01]fS61Q1;Q2wQ4`Q1lO4S62O2S63Q1nQ62!#fA6d!wr064O2S65O2S66!tS0!t#&!$>%$!t+,7O2S68!t+$7Q!sc%9O2S6:!sc7x!s^,;O2S6<!s^$;Q1iO2S6=O2S6>!s^7y!s^,?O2S6@!s^$?Q!vP$6AO2S6B!s^7z!s^,CO2S6D!s^$C!s^&EO2S6F!s^7{!s^,GO2S6H!s^$G!s^&IO2S6J!s^7|!s^,KO2S6L!s^$K!s^&MO2S6N!s^7}!s^,OO2S6P!s^$O!s^&QO2S6R!s^7~!s^,SO2S6T!s^$S!s^&UO2S6V!s^65!x--WO2S6X!s^$W!s^&YO2S6Z!s^72!s^,[O2S6\!s^$[!s^&]O2S6^!s^73!s^,_O2S6`!s^$_!s^&aO2S6b!s^74!s^,cO2S6d!s^$c!s^&eO2S6f!s^75!s^,gO2S6h!s^$g!s^&!z'$j!s^76!s^,kO2S6l!s^$k!s^&mO2S6n!s^77!s^,oO2S6p!s^$o!s^&qO2S6r!s^78!s^,sO2S6t!s^$s!s^&uO2S6v!#Dl$6wO2S6xO2S6yO2S6!sG${O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@Q4jQ2XQ5f!$/\Fp-0Q!$/_?g01^BS7A!$/d6g01^fS7B!$0$8!$0??!$/F$lO2S7Cg01_JS7DQ3b!$/;%S7Eg01`1S7F!sk7f3O6S7GO7Q2UQ3]O1Q7EO8!$/p@i2C4__p!$=6$CS7H!up&!xP'f0O2f!%=i%1lf!#S2'!$0%$!s+$CS7If0Q!%?k'!#?63!%SP'g!#<@37JO2!$,s$7!$H{'jO3!$0y,!$0m5i2D!$=A%6!s7$Di2E!s7&7!s7$E!xQhQ!xL9Q!xG:7G!$5cO7JO2O3Q7Dg01`US7L!sD$gQ11Q25O1O3S7M!xe&!x?-!t0Abg01a8S7N!t2&5eO2S7O!yT+P!x|C!xt'Q!xt+f1!xG%f0Q!wr+O2Q1nf!#@v$!x|7Rf0Q2X!x=L!x2%!x#%O4Q4jQ5iQ7?!}f$_Q5h!$:DG7HQ!zD$2!%'2,+01f!tKO!yLN!#Y=$3Ug01a_g01bKS7S!#JI$c4S7!$;|$xO2Q!s<$Q!s7&!#?Z$O2!s6'wO2O3O3g01c]O2!zI'O3Q!$Kw+dIS7U!si$!s+$!$L'$2O2f2g01dgS7V!#Y`$4f1Q!s2+!{$C!y\@7CQ7NQ!$L/%4O2S7W!$<B&!#3]'!|#Q!#4[84O6!|?J7W!|7$Q!{w77PO8!#5:DF4__x!#_&$F!{J'X!x9,1n!#52%Q1Ef3!{W&1f2!{V02!{V1!{\1F!{b'Yf0Q2_!$\0%!zH'fe!zJ%5!zJM!{o&lQ7>!s/$jQ5kg01eES7Z!u%$kg01f3!s1,hO3S7[!#<s$7\Q3jg01gMg01h3O2S7]O4S7^!sq$oQ7=!sz'nQ7\Q!sC%_!s:$rQ7<!sC'q!sC,`!s:$uQ7;!s/$sQ5t!}MP1k!#KE'!$_R$O2!s7&p,5Hlast!}_z!#8,~!#8,0bQ7D!$Ew,!uZ$!#7gS!}1$g!s]'!#7TG!#7Q0f0!tL-!#7N%1p!#7N6f0Q5s!wK^O4S7a!x|$yQ7:!s/$vQ5x!y,Q!#Pv&3MO2!s1%p,4Hlen!x}~!x}~!x}1NQ!#=l-17O1!$Ke'!y$R!#=d$w!yg,!y0Unf0!w+$!#=S'w!y';v!wO\O4S7b!xx$|Q79Q4jQ1mQ5{!y%Qs!#VR%!#ky$!xu~!xu~!xu<9!xpaz!xpRS7c!xs41r!xs-z!#CH8df0Q1m!wO[!#:Z$60Q78!x{$}Q5~!wc~!wc<!#N%E2SO2Q!#My-Q!#MV/!#A_CDg01hYQ!#IO-1qO2O3S7e!wpRf!#N8/2S!#N80Q2Mf1!$jn$7g!w{9hf0Q45!%|L$f!#<=~!#<=~!#<=0!#LqS7e!|~$O!#<0`!#C{'Q7g!#LT9f0Q44!$Vn%3Hsp!w6OS7i!|1&6Q77!s/$3Q65Q!#C`&Q7[Q62O4Q7]!sN&:Q76!s/$8Q69!sN17!sN/>Q75!s/$<Q6=!sN1;!sN/BQ7!s/%@Q6A!sN1?!sN/FQ73!s/$DQ6E!sN1C!sN/JQ72!s/$HQ6I!sN1G!sN/NQ71!s/$LQ6M!sN1K!sN/RQ70!s/$PQ6Q!sN1O!sN/VQ6~!s/$TQ6U!sN1S!sN/ZQ6}!s/$XQ6Y!sN1W!sN/^Q6|!s/$\Q6]!sN1[!sN/bQ6{!s/$`Q6a!sN1_!sN/fQ6z!s/$dQ6e!sN1c!sN/jQ6y!s/$hQ6i!sN1g!sN/nQ6x!s/$lQ6m!sN1k!sN/rQ6w!s/$pQ6q!sN1o!sN/vQ3G!s/$tQ6u!sN1s!sN'!#|{2!s$7S7j!s;5!#a_-g01i<S7k!#}I%D!#}I+A!#}I&7lQ5HO2S7m!}1&m!}1$!$;P%!#bO&7kQ7lQ5JO2S7n!sO&n!sO>KO2S7o!sO&o!sO>LO2S7p!sO&pQ5m!sO;MO2S7!$ze%7qQ5p!sO;NO2S7r!sO&r!$gy$!sO8TO2S7s!sO&s!#Cn$!sO8UO2S7t!sO&t!#>M$!sO8VO2S7u!sO&u!ul=2vQ5VO1S7vO2S7w!sW&wQ64!sW=7vO1S7xO2S7y!sW&y!sWAxO1S7zO2S7{!sW&{Q1i!sW>zO1S7|O2S7}!sW&}!uc=2vQ7|O1S7~O2S80!sW%80!sWA~O1S81O2S8!#87%82!sW@81O1S83O2S84!sW&4!sWA3O1S85O2S86!sW&6!sWA5O1S87O2S88!sW&8!sWA7O1S89O2S8:!sW&:!sWA9O1S8;O2S8<!sW&<!sWA;O1S8=O2S8>!sW&>!sWA=O1S8?O2S8@!sW&@!sWA?O1S8AO2S8B!sW&B!sWAAO1S8CO2S8D!sW&D!sWACO1S8EO2S8F!sW&F!sWAEO1S8GO2S8H!sW&H!sW'!$+m2!s$IS8IeQ8Ieg01jFS8J!t7$=Q5\g01kUS8KQ1!w[$LQ5_Q!s4$Q5HQ5eO4S8MQ2=Q!s@0J!s@&N!s@4K!s@&O!s@4LQ5mO4S8P!s@4MQ5pO4S8Q!s@4NQ1!s@$R!s@4TQ5wO4S8S!s@4UQ5zO4S8T!s@4V!tj&U!s@37vQ64O4S8V!s@4x!s@&W!s@4zQ1iO4S8X!s@4|!tP&Y!s@4~!s@&Z!s@381!s@&[!s@43!s@&\!s@45!s@&]!s@47!s@&^!s@49!s@&_!s@4;!s@&`!s@4=!s@&a!s@4?!s@&b!s@4A!s@&c!s@4C!s@&d!s@4E!s@&e!s@4G!s@&fQ2>Q8LO1S8g!$Bv4!s$ES8hO2S8ieQ8iQ4jQ1!#sj+!#>H%CQ2wf0O3S8j!}/&j!#<L%S8kpB!%]b$E!s_9!#jx$!sd%l!sd&l!sd+m!sd%S8n!sg<x!sb%!#>h%8o!sb+p!sb'q!sb<y!sb%!#>%%8r!sb+s!sb't!sb<z!sb%!#=B%8u!sb+v!sb'w!sb<{!sb%x!sb&x!#<C%S8y!sb'z!#|c$8{O2S8|O2S8}O2S8~O2!#nj$l4S90g01mRS91!s|$!vc$2Q8kepB0122Q4jQ8nQ8~Q1;Q90!%2s$!sM,m!sM/qQ8}!sM'z!sM0p!sM/tQ8|!sM%g01o8S92!sR0s!sR/wQ8{!sy&4!sM1v!sM/zQ3G!uH$20\S93f0O1Q8y!sH'!#F@0!vm2g022=S94!#Ep%F!#Ep+C!#Ep&95!zX'9!#=b%96!wn&!zU994Q95!zS097!s_&7!s_G!zK%9!#>F%98!sZG!zC%99!sZ&9!sZG!z;%9!#>}%9:!sZG!z3%9;!sZ&!$4b$!sZ+!#;h0S9<eQ9<eg023HS9=!w&&E!w&,B!w&+>!#4$22wQ5p!$@5$!s=0!$6w%!sB8x!s=9y!s=9z!s=9{Q1iO4Q!#5=0S9?O2S9@eQ9@Q1Pg024WS9A!$O^%D!v9$>Q5\g025fS9BQ!$b:$S9CO4S9DeQ9Dg0272S9Ep,2fxQ1wg028DS9FQ52g029ZS9GQ2>Q1@Q5]O1O1S9HQ5`Q8hQ9Cp+02GQ4_Q4`!vX&D!vX$Q1O!$Y%%EQ1yg02:gS9IQ5QQ1zO1S9JQ2=Q5]Q50!vT%!s4&QQ1W!s4,W!sK-yO1S9K!s7-!sm$L!s7-{O1S9M!s7-|O1S9N!s7-}O1S9O!s7'I!s/'!s85!$Ig&!$|>7!$|D%!&Bx$9P!$+g19QO1O2!tC,54!uF,0Q55!s406!s407!s408!s409!s4,X!s/'Y!s/'R!s/'S!sX->!sf0?!s40@!s40A!s40B!s40C!s40D!s40E!s40F!s40GO1!z6$]!$X{6!s$9S9R!sA=SQ2>g02<6S9TO1Q7vQ!|+%!#E_'!#EN'!#E='!#E+'!#Ds'!#Db'!#DQ'!#D@'!#D/'!#Cv'!#Ce'!#CT'!#CC'!#C2'!#By'!#Bh'!#BW'!#BF'!#B5'!#A|'!#Ak'!#AZ'!#AI'!#A8'!#A#'8f!s/&!#4-/z!#4-=z!#4-8z!#4-8z!#4-8!s=7{!s=9|!s=9}!s=9~!s=85!u-952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9!#I>$Q!#I3X!s$cS9UQ2>Q9B!#4]%\Q9BQ9B!#;h$V!sA2!s%&]Q1;O2Q8KO2Q5]!sQ%WO9S9XQ!$e8%Q3j!#<`$=BS9YQ3V!$eN$2S9ZQ5_Q!s9,Q!sZ,O4S9[O2Q1FQ9Zg02>QS9\Q1wQ9FQ52Q3kQ9GQ9Hg02?XS9]Q1O!#<r$g02@jQ1;Q4_O2S9^Q9CO5!s{+8Q9[O3dQ3lg02AJS9_Q1!&KD$10f1!$l@%FQ10f2O1f1f0!$qF&g02AhS9`f3f2O2Q!s/$1O2O3S9a!#n3$!sN%Q9`!&qU$!s/%0O2!sh&0f3O1!sA$!$nf%S9bQ9!%5@$0f4O1!t$$!sB&g02BRf2!tO%f0n20010!s#$12!s-%0i2G2b!$5@$Gi2H2b!$C`$Hi2I1n!s1$IS9cQ!uW49bpB112G!s+$H!s+$IS9df0Q19Q4LQ1gQ1OO1S9eQ3!#Oc$O!wL%!uR$!sK%!uT$Q19Q9eO2O3dO4i2J1HpB212Jf4!&~%$f0OL!$pN-g02C6S9f!#E2%H!#E2+E!#E2'gg02DAS9hQ9XO1S9i!wG%EQ2:Q1FQ2;Q!&vL$2EKS9jg02FYQ5`g02GgO2S9kQ9!#c4$2@O3S9l!$a`%!$s-'J!$s-4!tg%I0S9m!#DQ%FQ9gQ9XO4!$uL4H!#CI%F!$uL3gQ4}Q!u5$J:S9n!u5&oO2O1g02KBS9pQ9g!sb$g02LOS9q!sJ&rO!%-u&!#HY$!x%$1O!${G0!vT+I!vT,F!vT+sQ!vG0!un5K!un8Q!ui+GQ9s!ui:I!ui&G!ui:sQ!u\%Q9pQ9s!ss&!uJ9!$yH@J!t7&H!$yH8H!%$}C!$v`3Q1WO1S9tO3S9u!$y/8L!}z'v!v:/!#M0-!wU'f0!wQ3K!wQ,H!wQ+w!wQC!&g{%S9x!wT<IQ9w!wT:K!vC&I!wT:w!wT/!ss'!wT3!u<0L!u<,I!u<+yQ9if1!u<51b!#5L$S9z!uE&N!s5%{!ys>JQ9y!uE:L!uE&J!uE11!uE'y!uE/y!ss&!uE1!ykAN!t/&L!yk9L!ykJ!yU;P!ut%|O!%8VF!w9+N!w9,K!w9+}Q9if3!w986!t4%~!tC&Q!~'BM!t5&O!t5,L!t5':0!wP:!#QS&M!vG14!wP&:0!wP-:0!sP%!wP4!u047!u0$:1!u0&R!s5%!u3?N!u3&P!u3,M!u3+3!u3:P!u3&!&k615!u3'3!u3/3!sP%!u30!y[AR!t,&P!y[9P!y[bT!v4%4!y[H!w#29!sb%5Q!se3!vs0Q!vs&S!vs,P!vs+6!vs:S!ul&Q!ul18!vs'6!vs/6!sP%!vs2!tQ-R!tQ&T!tQ,Q!tQ+7!tQ:T!tQ&!&n819!tQ'7!tQ/7!sP%!tQ-!xDAV!t'&T!xD9T!xDbXf!%DNJ!vB+T!vB&V!vB,S!vB+8!vB:W!u=&U!u=1<!${b&^!sK&!sx'T!sx+9!v\/9!sj%!v\0!t93X!t9&!&p5$S::!t<+=Q1g!#]^$:;!sH,O3S:<f0!#fZ&!su$!s[3!tq+X!tq,U!tq+=Q9J!tq+=!t$%2>Q9T!$~H$!tv:Y!tv&!%f61>Q!tk%!%f6&!wa%e!xC$:<Q9cQ!#G+&1{Q:;!#F|&z!#F|11{!#F|':;!#F|%!#Fw$S:>!}P'!%GE$z!'HC,z!'HC$:;O3S:?!%@c%:;!sT$!u73[!u7&Y!w/&@!u:+@f0!s?,O3i2K1b!v~$Kf1Q1{f0O6!su5Z!su&X!v-1?!{P&!s=%O3g02MXS:A!|B>\!sp&Z!|B9Z!|Bb^!|BGf@Q4j!yd'!v8-!tR&Y!tR/!'E>4@O4S:!$vx$af@!#OV+:Q1bf@Q1}O2S:C!%7Q,S:D!sJ221O2S:EQ4XO3S:F!sD38O2S:GQ9tO3S:H!u_01bfB!#7W$I!uh&]!uh5S:JO2S:KO2S:LO2S:MO2S:N!%db$jQ:BQ:NQ!%9Z,f@!%9W$:O!u+0P!tf24AO2S:Q!%9W1:R!sM3CO2S:S!%9T$:T!sD3HO2S:U!%9Q$:V!sA0!u+$W!%9K$:XO2S:YO2S:ZO2S:[!{V&!uk%[!%`^%:!sf%f0!u/-!{3%S:\faQ:Of8Q4?Q3j!#O_$Q4?Q2!&8m$2S:]O6!v-$RQ:Z!t,3A!t,5!uj+!t0'^f]Q:Qf8Q4A!t0-A!t0-_!t0&TQ:Y!t03C!t014F!t#,`fYQ:Sf8Q4C!t#-C!t#-a!t#&VQ:X!t#3H!t#2I!t#,bfUQ:Uf8Q4H!t#-H!t#-cO6!sv3J!sv2K!sv,dfTQ:Wf8Q4J!sv-J!sv-eO6!#w3':Be!z5$!|E%:M!zB21fO2S:f!%>r0:g!sI0jO2S:h!%>l1:i!u%2!'Jj$!x+1!sx'!u1'jp+02QQ:ff8Q1f!u4,1f!u4-k!v+4!'KP$!y/2!tX'!t&'lp+02PQ:hf8Q1j!t&-j!t&-mO6O4!v'&!v6$:DQ:Lg02N2S:nQ1:Q:C!#:~/[!#:~+X!#:~'og02NPS:pQ9SQ1}!t'$1!{t+f<Q1}O1S:qQ3j!u,$!|5'2S:rO6Q:D!uV'!s?&Q:\Q:r!w:'!s;'!|l,eQ1bfA!t8$f0O6S:si2L1ApB212L!u<$FQ:KQ!u7&E!#BF&oQ!tp%21!tp+!$xP&9QO2S:tO1S:uf<Q21O1S:v!t~&:uO2O6!t]&:EQ:u!%T}':u!zT0X!wE'g02OZS:wQ1!#;a$gQ1gQ:tQ4W!#<~&:!#6'$Q1gO2S:x!&-X~!&-X59QO!&-/>26O2O3S:y!$Uy&VO2!&-$X9Q!&-$,26O2S:z!su&pB!&-'9!$ZLB8!wQ'u!w8$!x|&!#:n${f0O6!xw-HQ:J!xw'G!xw4!&J+$1Q9tf<Q28O1S:|!xc&9tO2S:}O6Q:H!x[&9t!x[/9t!x['Q:}!t`&9t!s=$!t`'8O2S:~!t`-2:Q2Af:f1g02P7f1Q2?Q2?Q3lf0O5O2i2M2Hr!s{$M!s+$0S;0!$Kj0i2N3Hms!sv$N!#C6$i2O4__rc!s4$O!s^$Ni2P4Hinv!s4$Pf1f0O2n211100001012!s/$0!#FS$Ji2Q3Hf!tG%Q!sSER2H!'Y<$R!sRC!s+$1!sL'0!sL-122000i2S1e!u-$Si2T4Hsok!s4$Ti2U3Hfb!s3$Ui2V3Hv!s3%Vi2W5Hpin!uy%Wi2X4Hsc!yU%Xi2Y4Hsc!&A\$Yp+02B!wD%!t[$!s51!td+0!u2:+02?!sU5!ua;!#DO$!%hw0;Q!%hi3:!%hi19!%hi8;Q!%h[3:!%h[19!%h[/!tG1<!tG5;!tG2:!tG9<!tG5;!tG2:!tG+Q!%co$!se-=!tG5<!tG2;!tG9>!s`5=!s`2<!s`&!#Ro@=p+02@!t8&!#IU6;!#IUC!tc$!%dB2?O!%dB:>O!%_x;?!#SEHS;1f!%gX,@!v&%!%gX%MQ1!%gX0A!v6$S;2!s9,@!v9$S;!v<DA!%gX$?!v99!s=%S;4!v<TC!v<<B!v<=C!v<?S;5!v?/6!sL'!%gU3@!y=2?!y=+EQ;2Q;!#Y7AAQ4M!v1-!ur$!tI/f!%gU,C!t9%!%dH%X!#;2'p+02D!tE$!t:AE!t:&C!wE9!s=%S;7O3S;8!wH=!%g>7F!w-=G!#N]5;9!w1/:O!%gA1!s4$A!up0Y!up,Y!s+$!u`-!t|?!yF4Q1XO2S;;O1S;<O3S;!&:d$ZQ;9O2S;>!|-5!s-$BQ4[!%cy/AQ4~!xW$!%cU'AQ4~!#|g,;?eS;@Q;?Q!%d[1BQ7l!%dA:BQ7l!sj/AeS;BQ;AQ!%d?1E!#Qf$;!#Sl-!ue,!sJ+AO2S;D!#Qf1;E!sP6CO2S;F!#Qi$;G!sG6HO2S;H!#Ql$;I!sG6JO2S;J!#Qr$;K!sG51fO2S;L!#LK0;M!sO6jO2S;N!#LQ1;O!$Hl$;PO2S;QO2S;RO2S;SO2S;TO2fKQ4jQ;EQ;TfG!s1$GQ;SfC!s1$IQ;Rf?!s1$KQ;Qf>!s1$MQ;Pp!#;6$jQ!t-$p!#9X$!%d?;;!#KV&9>Q!%a[4!w0$!sD'!%a'3;F!sD-!%`i3;H!sD-!%`Y3;J!sD-!%`93!vs$!sD'!%`13!vh$!sD'!%`%;;UeQ;UeQ5[Q9>!wN%5`O3S;VeS;WQ;VQ4jQ5gQ!%IPQ!%$7'!%EG+lO!$vkqQ7QQ!%A<1!t2P!$lL$!%A<lh!uWuXQ!%;19g!t?%!%;1Y!%:A-!%:0-!%9w-!%3|-!%-,pA!vFucQ!%&k4AO!%&k~!%&k%Q7fQ!%#9/!xsQ7iO4Q!$rtBQ7kQ95!$rU$;XO2Q1nQ;X!$nm995!$rU$;Y!sO&Y!sO>KO2S;Z!sO&Z!sO>LO2S;!&q%%;[!$rU995!$rU$;\!sO&\Q!$rU895!$rU$;]!sO&]!$rU995!$rU$;^!sO&^!$rU995!$rU$;_!sO&!%[s$!sO9VO2S;`!sO&`!ul=7vO2S;a!sO&a!$qt995Q7xO2S;b!sO&b!sO>zO2S;c!sO&c!$r=995Q7|O2S;d!sO&d!uC=7~O2S;e!sO&e!sO=81O2S;f!sO&f!sO>3O2S;g!sO&g!sO>5O2S;h!sO&h!sO>7O2S;i!sO&i!sO>9O2S;!$c]%;j!sO>;O2S;k!sO&k!sO>=O2S;!$cq%;l!sO>?O2S;!$|B%;m!sO>AO2S;!$|B%;n!sO>CO2S;!$dX%;o!sO>EO2S;!$|B%;p!sO>GO2S;!$|B%;qQ!$p}`;reQ;reQ8J!t&$hO2S;seS;tQ;sQ!$hH7E!$`n&;!$e^%;!$e^';!$e^%!sY$!s_7!$`s,;!$|/%;w!sd+!+->%S;y!sg<!$`{$;z!sb&z!sb+{!sb'|!sb<!$a'$;!${l%;}!sb+~!sb&<0!sb<!$a3$<1!sb%<1!sb'<!$`Z%S<3!sb<!$a;$<!${Q%<4!$hH&<5!sb'6!#FZ$<7O2S<8O2S<9O2S<:O2Q!$fM$!$h>$E!$fM%;!$fM-;yQ<:Q!$h>-!sM+x!sM/|Q<9Q!$h>-!sM+{!sM-<0Q<8!tC'2!sM0~!sM/3Q<7Q!$h9-!sM'<2!sM/6!$h9$Q!$h4%<5!$h4GQ94Q9g!y}'<!$dl%<;!$eHCg!yx0<!$}O%<<!s_G!yp%<=!sZ&=!sZG!yh%<!$~-%<>!sZG!y`&?!sZ&?!sZG!yX&!$~e%<@!$gm?<AeQ<AeQ!$gh'G!#pE+!$d6$O4Q9?O2S<BeS<CQ<BQ1PQ!$eu'!$HJ$CO4S<DeS<EQ<DQ!$e^+!$Oa%9GQ!$eG1I!$eG/!$G?$Q1W!#Vs%GQ1yQ9IQ!$e:=Y!s4,!$e:&!$e2'!$e&'!$dz'!$dr'!$dj\!$dm&!$d]3<FO1O2Q!$a1=<G!$/j&Q7vQ!$T^,!$TN,9WO9S<H!$T--!$Sq3!sE,O4S<IO!$Sq%Q!$Sl6Q9]Q1W!w:'!$SZ3<I!$SZ$!$0S-4MQ9t!#rS&WO!$PQ1M!$PQ+t!$0S/!$PL:!$Au+J!yi,G!#w0&<JQ9hQ<HO1S<K!$PB7Q9jQ9kQ<KO2!$P-&<LQ!$In0Q!$:P-HQ<JQ<H!$6r6J!yo&!$Kq4gQ4}Q<JQ9n!t[&M!$4m&<J!sX%9q!s@&NO!$O^H9wQ!uI0<LQ!$JZB!u+9K!u+&!$JZ<!t|,!$JZ&!tt:!#`{@L!t7&J!#`{8!s=%S<O!#eB>!#^Y$!#_$%!$O3$YO1S<PO3S<Q!#`|2!$KF2S<R!#4E-!#cX-!yb1M!yb,J!yb+S!w74!t7+!#[n$O!#b5$S<T!wN<KQ<S!wN:M!v=&K!yT:S!wN-<S!ss&!wN3!y3'}Q<K!$Nh,!tz+9zQ9|O3S<U!tq<L!sd$!tq8N!tq&!$MM1!$NV'}!yA/}!sP%!tq2!y9AP!t/&N!y99!s=%S<V!y9E!x{5!$J~2S<W!x{:9fQ:3Q<K!$N6,!v_,!$N,&S!x['X!vh<O!yd&Q!yd,N!yd+Y!w&:Q!uy&O!uy1!$N0&<Y!xu/Y!sP%!w&4!u&1:1Q:4O3S<Z!ty<P!ty&R!ty,O!ty+[!ty:R!ty&!$Lo1!$Mv&<[!ty/[!sP%!ty0!x{AT!t,&R!x{9!s=%S<\!x{W!x2%Vf1O2S<]!y/3^!y/:!vs05Q<]O3S<_!vs<S!vs&U!vs,R!vs+`!vs:U!ul&S!ul1!$Mv&<`!vs/`!sP%!vs2!tQ-TQ:8!t7:V!t7&!$LW1!$M\'8!t7-:8!sP%!t7-!x&AX!t'&V!x&9!$JI%<a!x&]!+;85S<b!~0;!v-'VQ:=!v-:Y!u%&!$J=1!$MH0Y!x9,V!x9+c!wY/c!sj%!vH0!t93Z!t9&!$H1$S<d!t<+=!$KS%!s@'eO3S<f!$MC1!sV0!tl/Z!tl,W!tl+g!$MC,<g!t'%!$MC0S<h!tt7[!tt&Y!v/1!$MF&!$KL%<iO!$MI/<fQ:>Q!$L9B]!t&&!'2h$S<j!t,+!$L9%!s?'k!$2s&!$L7=\!ss&!$KE1?!$KE/S<lO3Q!$L5?^!sn&\!zs9!s=%S<m!zs]`!zs7n!zs5!$L;-!v:/!tX&!v;'o!tX%!$L#2!$Ka-:EQ;<O3S<p!s:-GQ!#Ag$q!tt0!$KD'!'615S<rO2S<sO2S<tO2S<uO2S<v!$KD,<v!s/$PQ!$IL1]!$IL$:\fcQ:OQ!$Hn<]!$Hn$:^f_Q:QQ!$H5<]!$H5$:`f[Q:SQ!$G]<]!$G]$:bfWQ:UQ!$G,3]!$G,$:dfVQ:WQ!$FU2S<wQ!$FX+<u!t3$gQ!$Eo1]!$Eo$!$EQ$SQ:fQ!$E73]!$E7$!$Dp$RQ:hQ!$DV0S<x!t&$DQ<tQ!$DT7]!~7,Z!~7+yQ:pQ<G!$DO4Q:qQ!$D7&:!$7~$LQ4jQ<pQ<s!$CL2!sm+!$CL5<FO2S<zO1S<{Q!$CE'<{!$CE0<{!$0j'<{!ul$F!$=h$;<!}s'Q!$C@1<zQ;;Q!$C+~!$C+7<F!$C+0!$Bn+X!$BnZ<F!$Bn$:z!sk&!|>$!$Bd^<{!vW$eQ!$BZ2<qQ<r!$BZ2!x,,!$BZ&<PQ!$BS'<PO2S<|O6Q<q!wi'P!wi/<P!wi+<|!tO'P!s=$eQ!$BI/!$Ao2!s=$!$Ah%!s+$!$A`%!s+$P!$@WGQ!sLH!$AKc!tl$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yp+02D!$@o0D!$@oPA!$@oR!#7:%p!$>&$!$>i2<!$>i1;!$>i+!s`/>!s`5=!s`2<!s`&Q!$;`3N!$;`+N!y1$!sl-A!sl$S<}!s9,@!so$S<~O2Q!$9;@!tN0?!tN'1EQ<}Q<~!$9;CNp!$9;L]!$6I+]!}W+!x,$!tE$!$9;CNp!$9;+;7O3S=0Q!$7jG^!tG,^!s+$!t7-=!#l%$!$7jJ]O2S=1O1S=2O3S=3Q!$7_=!$7'$!$6E$!$/1$!#p'$!#dh$!#dNa[!v-&!#dNE^!#dN~!#dN5!'GB+S=4!#d?B=5!#d?I=6!#d??!sE,O4S=7!#d?D[!#d?;=7!#d?5NQ1gQ1[O1S=8!#dG&[!#dG2N!#dG'=8!#dGK!#d,$=6O1S=9!#d,>=9O!#d,'=:!#d,C=6!#d,9!yN$!#d,?!t[%;!#d,5!s@%<O!#d,K!uI0=:!#d,C!u+9K!u+&!#d,<!t|,!#d,&!tt:!#d,C!t7$!#d,%!#cn@=3!#3+,!#cn$^O1S==O3S=>Q!#cND<S!v>4!#buB!v>9M!u,&!#bu<!x<-!#bu%!v>4!w{'}Q=9!#bu,=:Q!#bgB!tc9N!tc&!#bg<!w{-!#bg%!tc2!#bgC!t/$!#bg%!#bP@!ws%=>Q!#b0A=9!#b0,=:Q!#aq?<Y!ur:Q!ti&!#aW<!wW-!#aW%!ur4!tQ+!#aI><[!tQ:R!tQ&!#a/<!tQ-!#a/%!tQ0!#a/C!t,$!#a/%!#`p@!wC,!#`D==:Q!#`6?<`!u`:U!tY&!#_t<!u`-!#_t%!u`2!#_t2!t79V!t7&!#_t<!t7,!#_t&!t7-!#_tC!t'$!#_t%!#_]@!vo,!#_4H!uF9Y!tA&!#_49<c!vW/!#^r%!uF0!sw3Z!sw&!#^X%=?Q<eO3S=@!#^[1=?Q!#]e;!sg$!#]e%!#]N2=@!#]NI!sk$!#Yx%=AQ!#]8J!s]$!#]8%!#\yG!sW$!#\y%!#\b@!wx,!#\9A=AQ!#[zI!#EZ$B!s:-GQ!#9s$CQ<rO2S=DO2S=EO2S=FO2S=G!#[Q,=GQ!#Y1/=FQ!#X0'=E!#X02!#Qx$=5!#WnL=BQ=D!#Wn8=5!#Wn6=4O2S=HO1S=I!#Wn+=I!#Wn0=I!#Lx'=I!#S'-=2!#Wn:=HQ=1!#Wn~!#Wn8=4!#Wn:]!#WnZ=4!#Wn+]!#Wng=I!vW$!#Wn4!yY$!#Wn8=5!#Wn+==!#Wn+==O2S=JO6Q=C!wi'=!wi0=!wi+=J!tO'=!s=$!#Wn~!#Wn~!#Wn~!#Wnr!sD-2!s/$!s'$!sFCi2Z2K!#4U$Zi2[3K2!%\Z$[!tA+!tp:i2\3K2!s3%\!tnCi2]2K9!s2$]!v{7!sR1^2K8!s2$^!sR=i2_3HfP!sM$_i2`3HfS!s3$`!vyCi2a3_H!u\%a!sSEb3_H!s3%b!sSEc2_H!s2$c!sR=i2d4Hcf'!y=$di2e5HPBL!s5%ei2f4Hsp!s4%fi2g3BLd!s3$g!|,%i2h3TD!s9%h!s9'i3T!sL&i!s9%!sX%i2j3BL!$|2$j!sX-ii2k3T!s?&ki2l3Cp!%?Q$li2m5C594!uH%m!uhEn5C593!ze%n!xIEo3C1!sS%o!sSEp3C!tW&p!xw?q1a!u@$qi2r3_H!{3%ri2s2M!y6%s!t9Et2M!yU%t!sRC!s+$a!sLHb!sLHc!tlEu3Ha!%$X$u!sSEv3Hs!'\0$v!sS'!}M7212q!tN%i2w2HD!s2$w!t,Ex4HPB!'Vy$x!sTEy3HS!sS%y!x1?z3H!{h&zi2{3HG!%&j${i2|2M!&x;$|!t;E}3HAG!s3$}!sSE~3HRC!s3$~!sSD302HBpB0130!vq=i313HF!u<$31i325Hbufp!s\$2i333P19!s3$3i343P18!s3$4!tJ+!|p;352HK!sR$5i362H!v+$36i375Hca!&6f$37i381X!s1$8i391m!s1$9i3:2m1!s2$:i3;4regs!s4$;!t'$!uI$2A!s+$@o").
Qed.

(* [comment removed for export] *)
Lemma sc_blk : forall (t : tree_id) regs m1 m X,
  (t = TL \/ t = TD) ->
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= (match t with TL => ds_l_max_code X | _ => ds_d_max_code X end) < 600 ->
  exists R,
    msteps s6u_segs (mkst regs (match t with TL => ((waddr! (AddrU.f__tr_flush_block + 0x11c)) : word) | _ => ((waddr! (AddrU.f__tr_flush_block + 0x12c)) : word) end) m s6u_rom) (mkst R ((waddr! AddrU.f_scan_tree) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw S /\ getr R 11 = zw (S + toff t)
    /\ getr R 12 = zw (match t with TL => ds_l_max_code X | _ => ds_d_max_code X end)
    /\ getr R 1 = zw (match t with TL => (addr! (AddrU.f__tr_flush_block + 0x12c)) | _ => (addr! (AddrU.f__tr_flush_block + 0x13c)) end)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros t regs m1 m X Ht HF HK (P18 & P19) Hbufp Hmc. open_fi HF. kd HK.
  pose proof (dsl_l_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cml. pose proof (dsl_d_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmd.
  destruct Ht as [-> | ->]; cbn [toff] in *.
  - run_open gC 10%nat NoDirs [RVal (EVar 41)] K3P [S; PB; 0; 0; 0; last; len; bufp; SP; ds_l_max_code X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "SCB1" g end.
    exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|].
    split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open gC 10%nat NoDirs [RVal (EVar 42)] K3P [S; PB; 0; 0; 0; last; len; bufp; SP; 0; ds_d_max_code X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "SCB2" g end.
    exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|].
    split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  all: match goal with |- ?g => idtac "SCBLEFT" g end.
Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* [comment removed for export] *)
Lemma trees_phase : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  let X1 := build_tree X TL in
  let X2 := build_tree X1 TD in
  let mcl := ds_l_max_code X2 in
  let X3 := scan_tree X2 TL mcl in
  let mcd := ds_d_max_code X3 in
  let X4 := scan_tree X3 TD mcd in
  let X5 := build_tree X4 TB in
  bt_safe X TL -> bt_safe X1 TD ->
  (0 <= mcl /\ mcl + 1 < 573) -> (forall i, 0 <= i <= mcl -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= mcd /\ mcd + 1 < 61) -> (forall i, 0 <= i <= mcd -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  bt_safe X4 TB ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m' s6u_rom)
    /\ FI m1 m' X5 /\ KR R /\ KR3 R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HK3 Hbufp. cbv zeta. intros S1 S2 Hmcl Hl15 Hdl1 Hty1 Hmcd Hd15 Hdl2 Hty2 S3.
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) 857 (addr! (AddrU.f__tr_flush_block + 0x110)) regs m1 m X ltac:(left; repeat split; reflexivity) HF HK HK3 Hbufp)
    as (R0 & Hms0 & HK0 & HK30 & A10 & A11 & A1 & Hfr0).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m X TL ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) HF S1 ltac:(apply ret_ok_even; reflexivity) A10
              ltac:(rewrite A11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & _ & Q2 & Hfr1).
  assert (HK1 : KR R1 /\ KR3 R1).
  { destruct HK0 as (K8 & K9 & K20 & K21 & K2). destruct HK30 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 20%bv eq_refl), !(Hfr1 21%bv eq_refl), Q2,
            !(Hfr1 18%bv eq_refl), !(Hfr1 19%bv eq_refl). repeat split; assumption. }
  destruct HK1 as [HK1 HK31].
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) 881 (addr! (AddrU.f__tr_flush_block + 0x11c)) R1 m1 ma _ ltac:(right; left; repeat split; reflexivity) HF1 HK1 HK31 Hbufp)
    as (R2 & Hms2 & HK2 & HK32 & B10 & B11 & B1 & Hfr2).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 ma _ TD ((waddr! (AddrU.f__tr_flush_block + 0x11c)) : word) HF1 S2 ltac:(apply ret_ok_even; reflexivity) B10
              ltac:(rewrite B11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK2)))) ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mb & Hms3 & HF3 & _ & Q2' & Hfr3).
  assert (HK3' : KR R3 /\ KR3 R3).
  { destruct HK2 as (K8 & K9 & K20 & K21 & K2). destruct HK32 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 20%bv eq_refl), !(Hfr3 21%bv eq_refl), Q2',
            !(Hfr3 18%bv eq_refl), !(Hfr3 19%bv eq_refl). repeat split; assumption. }
  destruct HK3' as [HKa HK3a].
  (* [comment removed for export] *)
  destruct (sc_blk TL R3 m1 mb _ ltac:(left; reflexivity) HF3 HKa HK3a Hbufp ltac:(cbn; lia)) as (R4 & Hms4 & HK4 & HK34 & C10 & C11 & C12 & C1 & Hfr4).
  destruct (call_sc _ _ _ _ _ _ _ _ _ _ _ _ _ HH R4 m1 mb _ TL (ds_l_max_code (build_tree (build_tree X TL) TD)) ((waddr! (AddrU.f__tr_flush_block + 0x12c)) : word) HF3
              ltac:(apply ret_ok_even; reflexivity) ltac:(left; reflexivity) ltac:(cbn [tsize]; lia) Hl15 Hdl1 Hty1
              C10 C11 C12 (proj2 (proj2 (proj2 (proj2 HK4)))) ltac:(rewrite C1; apply bv_eq; reflexivity))
    as (R5 & mc5 & Hms5 & HF5 & _ & Q2'' & Hfr5).
  assert (HK5' : KR R5 /\ KR3 R5).
  { destruct HK4 as (K8 & K9 & K20 & K21 & K2). destruct HK34 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr5 8%bv eq_refl), !(Hfr5 9%bv eq_refl), !(Hfr5 20%bv eq_refl), !(Hfr5 21%bv eq_refl), Q2'',
            !(Hfr5 18%bv eq_refl), !(Hfr5 19%bv eq_refl). repeat split; assumption. }
  destruct HK5' as [HK5 HK35].
  (* [comment removed for export] *)
  destruct (sc_blk TD R5 m1 mc5 _ ltac:(right; reflexivity) HF5 HK5 HK35 Hbufp ltac:(cbn; lia)) as (R6' & Hms6 & HK6 & HK36 & D10 & D11 & D12 & D1 & Hfr6).
  destruct (call_sc _ _ _ _ _ _ _ _ _ _ _ _ _ HH R6' m1 mc5 _ TD (ds_d_max_code (scan_tree (build_tree (build_tree X TL) TD) TL (ds_l_max_code (build_tree (build_tree X TL) TD)))) ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) HF5
              ltac:(apply ret_ok_even; reflexivity) ltac:(right; reflexivity) ltac:(cbn [tsize]; lia) Hd15 Hdl2 Hty2
              D10 D11 D12 (proj2 (proj2 (proj2 (proj2 HK6)))) ltac:(rewrite D1; apply bv_eq; reflexivity))
    as (R7 & md & Hms7 & HF7 & _ & Q2x & Hfr7).
  assert (HK7' : KR R7 /\ KR3 R7).
  { destruct HK6 as (K8 & K9 & K20 & K21 & K2). destruct HK36 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr7 8%bv eq_refl), !(Hfr7 9%bv eq_refl), !(Hfr7 20%bv eq_refl), !(Hfr7 21%bv eq_refl), Q2x,
            !(Hfr7 18%bv eq_refl), !(Hfr7 19%bv eq_refl). repeat split; assumption. }
  destruct HK7' as [HK7 HK37].
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) 905 (addr! (AddrU.f__tr_flush_block + 0x148)) R7 m1 md _ ltac:(right; right; repeat split; reflexivity) HF7 HK7 HK37 Hbufp)
    as (R8 & Hms8 & HK8 & HK38 & E10 & E11 & E1 & Hfr8).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R8 m1 md _ TB ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) HF7 S3 ltac:(apply ret_ok_even; reflexivity) E10
              ltac:(rewrite E11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK8)))) ltac:(rewrite E1; apply bv_eq; reflexivity))
    as (R9 & me & Hms9 & HF9 & _ & Q2y & Hfr9).
  exists R9, me. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7|]. eapply msteps_trans; [exact Hms8 | exact Hms9]. }
  split; [exact HF9|].
  split.
  { destruct HK8 as (K8 & K9 & K20 & K21 & K2). unfold KR.
    rewrite !(Hfr9 8%bv eq_refl), !(Hfr9 9%bv eq_refl), !(Hfr9 20%bv eq_refl), !(Hfr9 21%bv eq_refl), Q2y. repeat split; assumption. }
  split.
  { destruct HK38 as (K18 & K19). unfold KR3. rewrite !(Hfr9 18%bv eq_refl), !(Hfr9 19%bv eq_refl). repeat split; assumption. }
  intros r Hr. frw Hfr9 Hr. frw Hfr8 Hr. frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr.
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition mC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0x148)); (addr! (AddrU.f__tr_flush_block + 0x164)); (addr! (AddrU.f__tr_flush_block + 0x17c)); (addr! (AddrU.f__tr_flush_block + 0x194)); (addr! (AddrU.f__tr_flush_block + 0x1ac)); (addr! (AddrU.f__tr_flush_block + 0x1f0)); (addr! (AddrU.f__tr_flush_block + 0x208)); (addr! (AddrU.f__tr_flush_block + 0x220)); (addr! (AddrU.f__tr_flush_block + 0x238)); (addr! (AddrU.f__tr_flush_block + 0x250)); (addr! (AddrU.f__tr_flush_block + 0x268)); (addr! (AddrU.f__tr_flush_block + 0x280)); (addr! (AddrU.f__tr_flush_block + 0x298)); (addr! (AddrU.f__tr_flush_block + 0x2b0)); (addr! (AddrU.f__tr_flush_block + 0x2c8)); (addr! (AddrU.f__tr_flush_block + 0x2e0)); (addr! (AddrU.f__tr_flush_block + 0x2ec))] [].

Local Abbreviation BLL X i := (arr_get (ds_bl_tree_dl X) i).
(* [comment removed for export] *)
Definition MBP : list (Z * expr) := K3P ++ [(10, EAdd (EVar 32) (ELit 2748))].

Lemma mprobe_18 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> 0 <= BLL X 15 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m s6u_rom)
           (mkst R (if BLL X 15 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x164)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 15 <> 0 -> getr R 10 = zw 18)
    /\ (BLL X 15 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 15 = BLL X 15) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 15) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 15))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT18" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 15))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF18" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT18" g end.
Qed.

Lemma mprobe_17 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 1 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x164)) : word) m s6u_rom)
           (mkst R (if BLL X 1 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x17c)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 1 <> 0 -> getr R 10 = zw 17)
    /\ (BLL X 1 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 1 = BLL X 1) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 1) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 1))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT17" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 1))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF17" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT17" g end.
Qed.

Lemma mprobe_16 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 14 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x17c)) : word) m s6u_rom)
           (mkst R (if BLL X 14 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x194)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 14 <> 0 -> getr R 10 = zw 16)
    /\ (BLL X 14 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 14 = BLL X 14) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 14) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 14))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT16" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 14))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF16" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT16" g end.
Qed.

Lemma mprobe_15 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 2 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x194)) : word) m s6u_rom)
           (mkst R (if BLL X 2 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x1ac)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 2 <> 0 -> getr R 10 = zw 15)
    /\ (BLL X 2 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 2 = BLL X 2) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 2) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 2))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT15" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 2))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF15" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT15" g end.
Qed.

Lemma mprobe_14 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 13 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1ac)) : word) m s6u_rom)
           (mkst R (if BLL X 13 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x1f0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 13 <> 0 -> getr R 10 = zw 14)
    /\ (BLL X 13 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 13 = BLL X 13) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 13) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 13))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT14" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 13))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF14" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT14" g end.
Qed.

Lemma mprobe_13 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 3 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1f0)) : word) m s6u_rom)
           (mkst R (if BLL X 3 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x208)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 3 <> 0 -> getr R 10 = zw 13)
    /\ (BLL X 3 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 3 = BLL X 3) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 3) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 3))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT13" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 3))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF13" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT13" g end.
Qed.

Lemma mprobe_12 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 12 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x208)) : word) m s6u_rom)
           (mkst R (if BLL X 12 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x220)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 12 <> 0 -> getr R 10 = zw 12)
    /\ (BLL X 12 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 12 = BLL X 12) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 12) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 12))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT12" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 12))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF12" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT12" g end.
Qed.

Lemma mprobe_11 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 4 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x220)) : word) m s6u_rom)
           (mkst R (if BLL X 4 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x238)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 4 <> 0 -> getr R 10 = zw 11)
    /\ (BLL X 4 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 4 = BLL X 4) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 4) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 4))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT11" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 4))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF11" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT11" g end.
Qed.

Lemma mprobe_10 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 11 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x238)) : word) m s6u_rom)
           (mkst R (if BLL X 11 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x250)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 11 <> 0 -> getr R 10 = zw 10)
    /\ (BLL X 11 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 11 = BLL X 11) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 11) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 11))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT10" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 11))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF10" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT10" g end.
Qed.

Lemma mprobe_9 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 5 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x250)) : word) m s6u_rom)
           (mkst R (if BLL X 5 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x268)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 5 <> 0 -> getr R 10 = zw 9)
    /\ (BLL X 5 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 5 = BLL X 5) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 5) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 5))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT9" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 5))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF9" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT9" g end.
Qed.

Lemma mprobe_8 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 10 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x268)) : word) m s6u_rom)
           (mkst R (if BLL X 10 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x280)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 10 <> 0 -> getr R 10 = zw 8)
    /\ (BLL X 10 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 10 = BLL X 10) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 10) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 10))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT8" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 10))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF8" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT8" g end.
Qed.

Lemma mprobe_7 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 6 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x280)) : word) m s6u_rom)
           (mkst R (if BLL X 6 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x298)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 6 <> 0 -> getr R 10 = zw 7)
    /\ (BLL X 6 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 6 = BLL X 6) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 6) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 6))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT7" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 6))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF7" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT7" g end.
Qed.

Lemma mprobe_6 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 9 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x298)) : word) m s6u_rom)
           (mkst R (if BLL X 9 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2b0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 9 <> 0 -> getr R 10 = zw 6)
    /\ (BLL X 9 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 9 = BLL X 9) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 9) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 9))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT6" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 9))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF6" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT6" g end.
Qed.

Lemma mprobe_5 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 7 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2b0)) : word) m s6u_rom)
           (mkst R (if BLL X 7 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2c8)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 7 <> 0 -> getr R 10 = zw 5)
    /\ (BLL X 7 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 7 = BLL X 7) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 7) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 7))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT5" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 7))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF5" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT5" g end.
Qed.

Lemma mprobe_4 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 8 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2c8)) : word) m s6u_rom)
           (mkst R (if BLL X 8 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2e0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 8 <> 0 -> getr R 10 = zw 4)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 8 = BLL X 8) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 8) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 8))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT4" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 8))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF4" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT4" g end.
Qed.

(* [comment removed for export] *)
Definition mbv (X : deflate_state) : Z :=
  if negb (BLL X 15 =? 0) then 18 else
  if negb (BLL X 1 =? 0) then 17 else
  if negb (BLL X 14 =? 0) then 16 else
  if negb (BLL X 2 =? 0) then 15 else
  if negb (BLL X 13 =? 0) then 14 else
  if negb (BLL X 3 =? 0) then 13 else
  if negb (BLL X 12 =? 0) then 12 else
  if negb (BLL X 4 =? 0) then 11 else
  if negb (BLL X 11 =? 0) then 10 else
  if negb (BLL X 5 =? 0) then 9 else
  if negb (BLL X 10 =? 0) then 8 else
  if negb (BLL X 6 =? 0) then 7 else
  if negb (BLL X 9 =? 0) then 6 else
  if negb (BLL X 7 =? 0) then 5 else
  if negb (BLL X 8 =? 0) then 4 else
  if negb (BLL X 0 =? 0) then 3 else 2.

Lemma bblt_step : forall f X mb,
  build_bl_tree_loop (Datatypes.S f) X mb =
    (if 3 <=? mb then if negb (Len X TB (arr_get bl_order_a mb) =? 0) then mb else build_bl_tree_loop f X (mb - 1) else mb).
Proof. reflexivity. Qed.

Lemma mbv_eq : forall X, build_bl_tree_loop 17 X 18 = mbv X.
Proof.
  intros X. unfold mbv. unfold Len, tree_dl.
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 18) with 15 by (vm_compute; reflexivity). replace (18 - 1) with 17 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 15 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 17) with 1 by (vm_compute; reflexivity). replace (17 - 1) with 16 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 1 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 16) with 14 by (vm_compute; reflexivity). replace (16 - 1) with 15 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 14 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 15) with 2 by (vm_compute; reflexivity). replace (15 - 1) with 14 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 2 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 14) with 13 by (vm_compute; reflexivity). replace (14 - 1) with 13 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 13 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 13) with 3 by (vm_compute; reflexivity). replace (13 - 1) with 12 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 3 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 12) with 12 by (vm_compute; reflexivity). replace (12 - 1) with 11 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 12 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 11) with 4 by (vm_compute; reflexivity). replace (11 - 1) with 10 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 4 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 10) with 11 by (vm_compute; reflexivity). replace (10 - 1) with 9 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 11 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 9) with 5 by (vm_compute; reflexivity). replace (9 - 1) with 8 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 5 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 8) with 10 by (vm_compute; reflexivity). replace (8 - 1) with 7 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 10 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 7) with 6 by (vm_compute; reflexivity). replace (7 - 1) with 6 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 6 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 6) with 9 by (vm_compute; reflexivity). replace (6 - 1) with 5 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 9 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 5) with 7 by (vm_compute; reflexivity). replace (5 - 1) with 4 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 7 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 4) with 8 by (vm_compute; reflexivity). replace (4 - 1) with 3 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 8 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 3) with 0 by (vm_compute; reflexivity).
  destruct (arr_get (ds_bl_tree_dl X) 0 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. reflexivity.
Qed.

Lemma mbv_range : forall X, 2 <= mbv X <= 18.
Proof. intros X. unfold mbv. repeat (destruct (negb _); [lia|]). lia. Qed.

(* [comment removed for export] *)
Lemma mprobe_last : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> 0 <= BLL X 0 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2e0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw (if negb (BLL X 0 =? 0) then 3 else 2)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp Hv. open_fi HF. kd HK.
  assert (Ev : pb (ds_bl_tree_dl X) 0 = BLL X 0) by (apply pb_small; exact Hv).
  run_open mC 12%nat NoDirs [RVal (EApp1 4 (ELit 0))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
  split; [| fr_weak Hfr].
  let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; nf; rewrite Ev.
  destruct (Z.eqb_spec (BLL X 0) 0) as [E|E].
  - rewrite E. vm_compute. reflexivity.
  - replace (BLL X 0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). vm_compute. reflexivity.
Qed.

Lemma mb_chain : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  (forall k, 0 <= k < 39 -> 0 <= BLL X k < 65536) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw (mbv X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HKt Hbufp Hty. unfold mbv.
  destruct (mprobe_18 regs m1 m X HF HK HKt Hbufp (Hty 15 ltac:(lia))) as (R0 & Hms0 & HK0 & HKt0 & HV0 & HP0 & Hfr0).
  destruct (Z.eqb_spec (BLL X 15) 0) as [E0|E0]; cbn [negb].
  2:{ exists R0. split; [ exact Hms0|]. split; [exact HK0|]. split; [exact HKt0|]. split; [exact (HV0 E0)|]. exact Hfr0. }
  destruct (mprobe_17 R0 m1 m X HF HK0 HKt0 Hbufp (HP0 E0) (Hty 1 ltac:(lia))) as (R1 & Hms1 & HK1 & HKt1 & HV1 & HP1 & Hfr1).
  destruct (Z.eqb_spec (BLL X 1) 0) as [E1|E1]; cbn [negb].
  2:{ exists R1. split; [eapply msteps_trans; [exact Hms0|]; exact Hms1|]. split; [exact HK1|]. split; [exact HKt1|]. split; [exact (HV1 E1)|]. intros r Hr. rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_16 R1 m1 m X HF HK1 HKt1 Hbufp (HP1 E1) (Hty 14 ltac:(lia))) as (R2 & Hms2 & HK2 & HKt2 & HV2 & HP2 & Hfr2).
  destruct (Z.eqb_spec (BLL X 14) 0) as [E2|E2]; cbn [negb].
  2:{ exists R2. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; exact Hms2|]. split; [exact HK2|]. split; [exact HKt2|]. split; [exact (HV2 E2)|]. intros r Hr. rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_15 R2 m1 m X HF HK2 HKt2 Hbufp (HP2 E2) (Hty 2 ltac:(lia))) as (R3 & Hms3 & HK3 & HKt3 & HV3 & HP3 & Hfr3).
  destruct (Z.eqb_spec (BLL X 2) 0) as [E3|E3]; cbn [negb].
  2:{ exists R3. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; exact Hms3|]. split; [exact HK3|]. split; [exact HKt3|]. split; [exact (HV3 E3)|]. intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_14 R3 m1 m X HF HK3 HKt3 Hbufp (HP3 E3) (Hty 13 ltac:(lia))) as (R4 & Hms4 & HK4 & HKt4 & HV4 & HP4 & Hfr4).
  destruct (Z.eqb_spec (BLL X 13) 0) as [E4|E4]; cbn [negb].
  2:{ exists R4. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; exact Hms4|]. split; [exact HK4|]. split; [exact HKt4|]. split; [exact (HV4 E4)|]. intros r Hr. rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_13 R4 m1 m X HF HK4 HKt4 Hbufp (HP4 E4) (Hty 3 ltac:(lia))) as (R5 & Hms5 & HK5 & HKt5 & HV5 & HP5 & Hfr5).
  destruct (Z.eqb_spec (BLL X 3) 0) as [E5|E5]; cbn [negb].
  2:{ exists R5. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; exact Hms5|]. split; [exact HK5|]. split; [exact HKt5|]. split; [exact (HV5 E5)|]. intros r Hr. rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_12 R5 m1 m X HF HK5 HKt5 Hbufp (HP5 E5) (Hty 12 ltac:(lia))) as (R6 & Hms6 & HK6 & HKt6 & HV6 & HP6 & Hfr6).
  destruct (Z.eqb_spec (BLL X 12) 0) as [E6|E6]; cbn [negb].
  2:{ exists R6. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; exact Hms6|]. split; [exact HK6|]. split; [exact HKt6|]. split; [exact (HV6 E6)|]. intros r Hr. rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_11 R6 m1 m X HF HK6 HKt6 Hbufp (HP6 E6) (Hty 4 ltac:(lia))) as (R7 & Hms7 & HK7 & HKt7 & HV7 & HP7 & Hfr7).
  destruct (Z.eqb_spec (BLL X 4) 0) as [E7|E7]; cbn [negb].
  2:{ exists R7. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; exact Hms7|]. split; [exact HK7|]. split; [exact HKt7|]. split; [exact (HV7 E7)|]. intros r Hr. rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_10 R7 m1 m X HF HK7 HKt7 Hbufp (HP7 E7) (Hty 11 ltac:(lia))) as (R8 & Hms8 & HK8 & HKt8 & HV8 & HP8 & Hfr8).
  destruct (Z.eqb_spec (BLL X 11) 0) as [E8|E8]; cbn [negb].
  2:{ exists R8. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; exact Hms8|]. split; [exact HK8|]. split; [exact HKt8|]. split; [exact (HV8 E8)|]. intros r Hr. rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_9 R8 m1 m X HF HK8 HKt8 Hbufp (HP8 E8) (Hty 5 ltac:(lia))) as (R9 & Hms9 & HK9 & HKt9 & HV9 & HP9 & Hfr9).
  destruct (Z.eqb_spec (BLL X 5) 0) as [E9|E9]; cbn [negb].
  2:{ exists R9. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; exact Hms9|]. split; [exact HK9|]. split; [exact HKt9|]. split; [exact (HV9 E9)|]. intros r Hr. rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_8 R9 m1 m X HF HK9 HKt9 Hbufp (HP9 E9) (Hty 10 ltac:(lia))) as (R10 & Hms10 & HK10 & HKt10 & HV10 & HP10 & Hfr10).
  destruct (Z.eqb_spec (BLL X 10) 0) as [E10|E10]; cbn [negb].
  2:{ exists R10. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; exact Hms10|]. split; [exact HK10|]. split; [exact HKt10|]. split; [exact (HV10 E10)|]. intros r Hr. rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_7 R10 m1 m X HF HK10 HKt10 Hbufp (HP10 E10) (Hty 6 ltac:(lia))) as (R11 & Hms11 & HK11 & HKt11 & HV11 & HP11 & Hfr11).
  destruct (Z.eqb_spec (BLL X 6) 0) as [E11|E11]; cbn [negb].
  2:{ exists R11. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; exact Hms11|]. split; [exact HK11|]. split; [exact HKt11|]. split; [exact (HV11 E11)|]. intros r Hr. rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_6 R11 m1 m X HF HK11 HKt11 Hbufp (HP11 E11) (Hty 9 ltac:(lia))) as (R12 & Hms12 & HK12 & HKt12 & HV12 & HP12 & Hfr12).
  destruct (Z.eqb_spec (BLL X 9) 0) as [E12|E12]; cbn [negb].
  2:{ exists R12. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; exact Hms12|]. split; [exact HK12|]. split; [exact HKt12|]. split; [exact (HV12 E12)|]. intros r Hr. rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_5 R12 m1 m X HF HK12 HKt12 Hbufp (HP12 E12) (Hty 7 ltac:(lia))) as (R13 & Hms13 & HK13 & HKt13 & HV13 & HP13 & Hfr13).
  destruct (Z.eqb_spec (BLL X 7) 0) as [E13|E13]; cbn [negb].
  2:{ exists R13. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; exact Hms13|]. split; [exact HK13|]. split; [exact HKt13|]. split; [exact (HV13 E13)|]. intros r Hr. rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_4 R13 m1 m X HF HK13 HKt13 Hbufp (HP13 E13) (Hty 8 ltac:(lia))) as (R14 & Hms14 & HK14 & HKt14 & HV14 & Hfr14).
  destruct (Z.eqb_spec (BLL X 8) 0) as [E14|E14]; cbn [negb].
  2:{ exists R14. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13|]; exact Hms14|]. split; [exact HK14|]. split; [exact HKt14|]. split; [exact (HV14 E14)|]. intros r Hr. rewrite (Hfr14 r Hr). rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_last R14 m1 m X HF HK14 HKt14 Hbufp (Hty 0 ltac:(lia))) as (RL & HmsL & HKL & HKtL & HVL & HfrL).
  exists RL. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13|]; eapply msteps_trans; [exact Hms14|]; exact HmsL|]. split; [exact HKL|]. split; [exact HKtL|]. split; [exact HVL|]. intros r Hr. rewrite (HfrL r Hr). rewrite (Hfr14 r Hr). rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr).
Qed.
End Walk.
End FXG.
