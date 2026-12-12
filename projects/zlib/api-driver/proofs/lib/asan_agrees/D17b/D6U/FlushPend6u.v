                                                  
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  DeflBlkApi6u DeflKit6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FlushPend6u () := KReplay.lz_vm "#$nWC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C!tLU4D17b3D6U9DeflKit6u2DIC<!so];FlushPend6u3FXG4Walk6FPREGS!v_25Logic3and!vz4!sA%2eq00C8!vrUPropExec4getrK!xHD!y]>1Z!yV/!tj-4True01C9!tlT2E1:SymEx2Expr2zw!sjY8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3sub!sC<2lt!us@1!s`>eC!{Ur:ds_pending!uD=pow!tFs<cs_avail_out!t's7ds!wf%!s~r>!vK,!u,$!vO<add!sC=mul!tgwlit_bufsize!wswtota!ws$!#3=9x00I!#3=T6CatSim6msteps!#6N`6Segs6u8s6u_segs!#4t_mkst!t[f7s6u_rom!#8,s8fp_tower!#;h;4bool00!#5@X9!#6+$Tac6reg_inK!t5<list!#7W3!sF31K!tuA2!tuY7BitsLib2BR!#<xiFd!sojRZ!}<s9ds_wind!#73t7ds_prev!s~whead!v$x_!#5@wds_hash!t'%!zR`6BR_out!#?Pa;dsl_scalars!sqb:dsl_arrays!vUf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#?`'bufC!#IL7notK!#MFB2!v2`5cell!xUc8p!#4u%!t{<3na!#9I>!sE$1!{&f6ZIface7arr_len!sxrget!#K,dprev!slehea!{/[Z!#47&z!#47c!sq'9zsl_inpu!#B@_<DeflBlkApi6u:zsl_outA6u!#=Vh6RZmisc!ssi3CST!ual5rod!u\k3GDo!{\m3arr!#=#r8cs!yA&!#Mf:6of_natC!#5P;length!tgs:cs_out_rev!#7476eq_in!#D|i<region_fact!}4c6zp!#?~]!sl'5zp_in!uTi9dsh_flush!svi8!#=P$_iI!#\4<0C4!yf&9micromega;ZifyClasses;rew_iff!xN7Peano2lt!siB5mkrelI!#:d?0!{=34Znat5Nat2Z6inj_lt!#^I72eq01I!tN5:ZM!tY,!sw$!vd$!#dw=!#N^$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#SyA1!sxA=!sx0C!xo<4find!#6{;3fs!#7@,5Lists7ListDef3nth!x;=prod!#WdW3D6S@!#;w,_free3ZRFK!t:A1!u;=sndC!#iH?;bv_unsigned!#>#k6zrh_S8!#;?<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_O!#:hh5dsh_K!{k_Slow6_1!{k$6wf_lbs!ti_4DS6u<ds6u!#mL'!#P^^4cell!t^d@!t^/!#mfY!sx?buf!#Ada=zsl!#oU,!ssa<zsl_next!srf!tg$!#lI'!#FG78!#FG$_r!#tc?3!#5w@4BvWf!#Cdiapart_ij!uqY:FillWinMem5!sp$!#9Yj:zr_!#Hu$s!#7Y;8eqb_spec!#;>;7reflec!#DH5!#sG+eqb!#oBU7CatExec6wbytes!$+d:?!s<26BvBase=Z_to_le_!sc$K!#=i96Forall02I!~tY!#n4$8sidecond!#n|Z!sn+c_deno!|3Z!#oj+3mkE!#>\<app!t/c6NoVa!#_?Z!sm,2F!#rMc3F0'K!x'i5!snY!$'/,4expr02!t^j1K!$5??5Instr;branch_!u8p;!snj3!u8T1!tHj1!wJj3!sn`6!#6^$!x8V!#im`<cell_read_at!#S0?3!sD@2!#P_D3!sIE2!#Q&H!$2e<9mod_small!#WhA9and_morph!sOB6eq_if!#nU88!#Y<$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#Z:Dapp!#Ys=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!w>;>pow_pos!sNC:pow!sJ&K!#TR?!#[%/!y,E5Psatz06!sOK2!tLN1!#[KE8!zwI3!sqF5!sJF!|YF7!$2B^3rdnC!#6]b2ed!#wZC1!#C2Rbytes_le_to_Z!vHF7!#dW75False!#_77!ve2!wTG6!$8F8or!t/8!zN84!tX>3Pol!#`?F4!#F9B1!#EI_9scs!#EJh=!t^%_of_rev!#g'73and!t~[!t7,7pins_okI!#>hh!x<L5!sOK7!|sevv!vDc8vb_go!#Hre8f!soj7rg!so$I!#B0f!#N#`7flat_ok!sk`6sok_ok!#5BJ>Riscv!sE+8store!tR\!vu,>symex_!su'!#4d2!#rZ%e!#qpEe!#?jA7!#si%!#f_<to_na!#3Pc8!y?&!z0d;!v9&oundC;!srT!#Zj'!$Eg23fpC!#J6_9sym!$Yf%!#L_j4!snj<!}Uasentry00K!slg1I!w'j!#34`3run!zId!uH$!t]%!$_H=N00!#bv@5bv_eq!#5S`regs!#5Sd_reg!#8bdchang!$?[Z!sn-sr_pi!$BoZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#C[^!v-+_lo!#p>Y!#3^,6szwrap!#h2<add_comm!#7In>!#fx&_sx32u!$,j9x!#Edd:!$V,$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma cell_low4u : forall segs m a v, cell segs m a 8 v -> 0 <= a -> a + 8 <= 2 ^ 64 -> cell segs m a 4 v.
Proof using .
  intros segs m a v H Ha Ha8. unfold cell in *.
  pose proof (rdn_firstn segs m 8 (zw a) _ 4 H ltac:(lia)) as H4. exact H4.
Qed.

Lemma le_bytes_sx32u : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof using . intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.

Lemma fp_len_equ : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof using .
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.

Definition fpa_pc (X : deflate_state) (pz pc : word) : word := if fp_len X =? 0 then pz else pc.

(* [comment removed for export] *)
Lemma zext32_smallu : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof using .
  intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Definition fpC : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_flush_pending + 0x30)); (addr! (AddrU.f_flush_pending + 0x60)); (addr! (AddrU.f_flush_pending + 0xc0)); AddrU.f__tr_flush_bits; AddrU.f_memcpy; (addr! (AddrU.f_flush_pending + 0xd8))] [].
(* 1.4 UBSan flush_pending (      ): a 32-byte frame (ra, s0, s1, s2; 1.3.1: 48 with s3); len = min(pending, avail_out)
   is computed in s2 from the 64-bit pending (`ld s2,40(s0)`); the epilogue starts at         (1.3.1:        ) *)

(* [comment removed for export] *)
Definition FP_CLOB6u : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK48 : FR + 48 <= K.
Hypothesis HFR0 : 0 < FR.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp K FR).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp K FR).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Definition fVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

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
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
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
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (fVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fpC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (fVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs fpC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let HKF := fresh "HKF" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

(* [comment removed for export] *)
Local Ltac di_frames HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_frames HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
          let H2 := fresh "HDI" in
          pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.DeflBlkApi6u.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FPS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + -32) 8 (bv_unsigned (getr regs0 18)).

Lemma FPS_write_other : forall m regs0 (b : Z) bs,
  FPS m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 48) -> 48 <= SP <= 2 ^ 63 ->
  FPS (wbytes m (zw b) bs) regs0.
Proof using .
  intros m regs0 b bs (C1 & C8 & C9 & C18) Hb0 Hb1 Hd Hsp. unfold FPS.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma FPS_agree : forall F m m' regs0,
  FPS m regs0 -> agree_out F m m' -> disj_franges F (SP - 48) 48 -> 48 <= SP -> SP <= 2 ^ 63 -> FPS m' regs0.
Proof using .
  intros F m m' regs0 (C1 & C8 & C9 & C18) Hag Hd Hsp Hsp'. unfold FPS.
  repeat split; (eapply (cell_agree_out s6u_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

(* [comment removed for export] *)
Definition FPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (9, EVar 35%nat); (2, EAdd (EVar 33%nat) (ELit (-32)))].
Definition FPREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 9 = zw strm /\ getr R 2 = zw (SP - 32).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fp_a : forall regs m1 m X,
  DI m1 m X -> getr regs 10 = zw strm -> getr regs 2 = zw SP ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_flush_pending) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_flush_bits) : word) M s6u_rom)
    /\ DI m1 M X /\ FPS M regs
    /\ FPREGS R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_flush_pending + 0x30)) : word)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10]%bv = false -> getr R r = getr regs r).
Proof using HFR0 HK48 HL.
  intros regs m1 m X HDI P10 P2. open_di HDI.
  zs_cell Zs (@zsl_state) C56.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  apartF 0%nat 6%nat A06.
  run_gen_open [(10, EVar 35%nat); (2, EVar 33%nat)] 25%nat [false; false]
    [RVal (EVar 32)] NoBounds (@nil Z). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  clear_aparts.
  di_frames HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
  ex2. split; [exact Hms|]. split; [the_DI|].
  split; [unfold FPS; repeat split; frame_cells|].
  split; [unfold FPREGS; repeat split; reg1 HR Hfr|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fp_c : forall regs m1 m X,
  DI m1 m X -> FPREGS regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_flush_pending + 0x30)) : word) m s6u_rom) (mkst R (fpa_pc X ((waddr! (AddrU.f_flush_pending + 0xc0)) : word) ((waddr! AddrU.f_memcpy) : word)) m s6u_rom)
    /\ FPREGS R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 18 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrU.f_flush_pending + 0x60)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 16; 17; 18]%bv = false -> getr R r = getr regs r).
Proof using HFR0 HK48 HL HWF.
  intros regs m1 m X HDI (P8 & P9 & P2) Hpd Hav Hpo. open_di HDI.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_equ X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  assert (P2' : getr regs 2 = zw (SP + -32)) by (rewrite P2; f_equal; lia).
  unfold fpa_pc.
  Local Ltac fpc_fin R Hms HR Hfr :=
    exists R; split; [exact Hms|]; split; [unfold FPREGS; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  (* 1.4: `bltu s2,a0` tests pending < avail_out (1.3.1 tested avail_out < pending) *)
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EL : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EL.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run_gen_open FPINS 30%nat [false; false; true; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fpc_fin R Hms HR Hfr.
    + run_gen_open FPINS 30%nat [false; false; true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fpc_fin R Hms HR Hfr.
  - assert (EL : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EL.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run_gen_open FPINS 30%nat [false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fpc_fin R Hms HR Hfr.
    + run_gen_open FPINS 30%nat [false; false; false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fpc_fin R Hms HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fp_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Lemma fp_d : forall regs m1 M0 X len,
  DI m1 M0 X -> FPREGS regs -> getr regs 18 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_flush_pending + 0x60)) : word) M0 s6u_rom) (mkst R ((waddr! (AddrU.f_flush_pending + 0xc0)) : word) (fp_tower M0 X len) s6u_rom)
    /\ FPREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HFR0 HK48 HL HWF.
  ltac2:(KReplay.run1z (kr_t_FlushPend6u ()) [] "#4jAp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf3f2f1O<g0075S1Ef5O1g008MS1Fg008hS1G!t_%9BS1Hf6g00:CS1IQ!ui$:fS1J!tn$S1Kg00;DS1LO3S1MO2g00;`S1Np,1SO1O3Q1FQ!ss$Q1Hf6Q!si$Q1JQ11Q!v6%OO1S1PQ!sg%QO2Q1Ng00<dS1Rp,1p!uz%SO3!sl9!w',T!si&U!si'=jS1VQ1V!uq&2FRO2S1W!s]$!wI$XO2O1S1YO3O2!t+,7!t+1!tm$ZO1S1[!t/&\!t/$f3!uT&g00>GS1]g00>cS1^f4O2S1_g00?AS1`f4g00?]S1af5O1O2O2Q1]Q1af6!w9$A8S1bQ1T!v1'!s%+!uL&c!s,%dO1S1eO2S1fO2!vq$`!w[$AUS1gg00C2S1hf7!sS%i!t2&iQ!t%&XO2S1j!tJ%`Q1^g00DJS1kf8O1!s:$g00EiS1lQ1kf9O1f8!x6$FFS1mg00FcS1n!y\$O1!tv$!w~$oO2S1p!t\'!s|%HBS1qQ1hf:!tX%r!tX&rQ!u[,!{_$sO2S1tO2!t6$I_S1uQ1>!s%$Fg00J9S1vg00K<S1wg00LHS1xp,2fxf?!wd$<!wd'!s%81!s+-dO1!s$'S1y!s3,!s9'z!xC&{f=g00MIS1|O5Q!t<'0!t<=!wl%!sx6}!sx&~g00NTS20f=f<f;O3Q1|O5!{w&Ef0O1!~F$5O1S21Q1Gg00OnS22g00PNS23f0g00QUS24Q21!zR14O1S25O1!t8%26Q!sJ31!sJ&7!sJ+8Q!sn62!z$-29O1S2:!sW+;!s{6!sJ%<!sJ+=!s{7cO1S2>!sJ&g00R5S2?Q2!t2$@O3!s$'S2A!xk$RUS2BO3S2C!}9,2f1O2S2DQ1HfAf1O2O3!#5U$i201rpB1120O2O2i211RpB0121O2!sH%!s+Gf0!t9,8Q1M!~-$!#4^79Q!#4@$!#4,/9Q!#3j$!#3>%!sU-:!sU7:!sU,!s;,;Q!#3M&7!tC+]Q1^f8O2S2EQ1`f8Q1af9!#39/!wd$!~_,:Q1gQ1hf;!x/%F!sN%2FQ!~J/Q1kf<!~E&Q!~@%=O1f<O2Q!}t0Q!}o%>!sr%G!sr&GQ!}\%Q!}W-Q1vQ1w!|2+CQ1{fAQ!|F3~Q20fAf@f?!{`721Q!x_+!xV%E!xb%H!xY'!xT,!xOa<!wZ7=!wZ7>!wZ+:!wZ1;!v[$f;Q1a!vi%!wW+=!wW1=!wW&!vc&I!vc&I!wW4?!wW1@O1f?!wW:A!sr%J!sr&J!wW&f@Q!#>1QDfCfBO<!#6`$S5S2K!x4$J!#6:6!#6O72Q2<!#5C12LO1S2M!s<3N!s}71Q!sO5O!tN:1Q2L!sR1O1S2Pg00T6!u_>O6S2Q!v,1Q1pfDfCO;!un%U?S2R!vUPEfDg00VHS2SfCO1g00WbS2T!s2&Y:S2UfCO1Q1hfCO1O?!~o'Cg00ZRS2V!sD$2V!#<-%!#3g+Cg00[lS2W!sG%W!sG-GQ1CQ1n!s~%!#<h&O3O2!}ABHQ1{fF!}A9FfEfD!}AIJ!#6q-!}>5f0Q!yR%2NQ2OQ2PQ!w;7FfE!w;$Q!w6RHfGQ2SfFO1Q2T!s,%U!s,$1hfF!w#0Q2V!sF%!vz6Q2W!sB%!vu7F!vu9!tyTIfHQ2SfG!ty%!s,$U!s,$1hfG!ty4G!ty>G!ty;G!ty5!xn>LQ1{fJ!xn9JfIfH!xnIN!xnE!vGQKfJQ2SfI!vG%!s,$U!s,$1hfI!vG4J!vG>J!vG;J!vG7!s{-K!s{>K!s{;K!s{3!wB>PQ1{fN!wB9NfMfL!wBIR!wBD!uI+M!uI>N!uI;N!uI5!s]-O!s];O!s]1!u~>TQ1{fR!u~9RfQfP!u~IV!u~KWfQ!u';R!u'1g00]I!#4fCTfSf=!#;m&^NS2X!sY/fT!sR'fSO8!sK%_YS2YQ1w!sB%fSO4!s>%`cS2ZfSO1!s5%b:S2[!sM'p!sM,cCS2\!tY+fTO!#Pc%dJS2]!sz%g00eNS2^!vR%2]fTg00fVS2_!#S$$Q1pO3!#T^$gcS2`!uy$A!sw&0O1g00h<S2aQ1@O1S2bO3O1S2cQ!sP'!w4$1Q!s?%!w9%i221x!w>$2O!s$0!tP$!v21U!v2+T!v2$Q!v,%!s=$fT!u^$Q2ZfT!v$$Q!u{%U!sV&!sC%!uv-U!u[+!sf$Q!ul-UQ!ug3Q!u;/W!u;4!u65!zw>YQ1{fW!zw9WfV!tg%!zwE[!#6;D!v\1W!v\+V!v\/X!v\$W!v\+W!v\/X!sV$W!v\5X!vK+X!v\3X!v\AZ!v\H!tl'Y!tl$X!tl+X!tl/Y!tl$X!tl5Y!t[+Y!tl3Y!tlA[!tlD!xH>]Q1{f[!xH9[fZ!te%!xHE_!xHE!v:$[!v:$Z!v:+[!v:/\!v:$[!v:5\!v%+\!v:3\!v:A^!v:F!tW$\!tW/]!tW$\!tW5]!tF+]!tW3]!tWA_!tWB!wi>aQ1{f_!wi9_f^!tc%!wiEc!wiEZf^!u}/`!u}$_!u}5`!ul+`!u}3`!u}Ab!u}D!tK'a!tK$`!tK5a!t:+a!tK3a!tKAc!tK@!wH>eQ1{fc!wH9cfb!ta%!wHEg!wHE!uq$c!uq$b!uq5d!u`+d!uq3d!uqAf!uqB!t61e!s}+e!t63e!t6Ag!t6>!w#>iQ1{fg!w#9gff!t_%!w#Ek!w#E!u\-g!uK+h!u\3h!u\Aj!u\@!sh$i!sy3i!syAk!sy<!vU>mQ1{fk!vU9kfjfi!vUIo!vUE]fk!uG3l!uGAn!uG>!sf$m!sfAo!sf:!v,>qQ1{fo!v,9ofnfm!v,Is!v,Go!u4Ar!u4:fV!#P-RrfqQ2SfpO1Q2T!s,%U!s,$1hfp!#P-%g00h^S2dQ1wfrg00iaS2e!tl'JQ13O1g00jiS2fg00kHS2g!s8$kgS2hQ1CQ2SfqO1O2g00m9S2i!s:/O7!ww$!t'+nKS2j!t''TQ2f!s%$g!#\u$kQ!sw&T!sc%Q!sr&T!sr9oQS2l!sr-!se+U!se1U!se-g010WS2m!sj$Q!#u_&!v^&1SQ1h!sS$6!sQ%1bS2n!sQ$!sH$!sD'!#J~$12kS2o!sA23!sA%4?S2p!wpPsfr!sj'<g015LS2q!sN$!vi&!u|&!uD&!sQ'5O!#?s/!{C<vQ1{ft!{C9tfsfr!{CIx!{CE!wd$tQ!yX3!xU'!wi'Sfs!wi/!s5&!xP/uQ!y?0!y2-t!y21t!s`6!y,:!s`0U!s`0!y$$u!y$9t!y$&Q!x{%u!x`+t!x{&Q2o!s<2!#5>$!xqQvfu!se'<Q!xl-t!xl%!s,$!u'$!sL'!xl2!uv'v!vX<u!vX1u!vX3v!vX<!s`0U!s`0!vX$v!vX9u!vX1v!vB+u!vX-!s<1!vXW!tN$!se%!vX0u!vX%!s,$!u'$!sL'5!|DHzQ1{fx!|D9xfwfv!|DI|!|DJx!w~<w!w~1w!w~3y!w~<x!w~1x!w~3y!w~9x!w~1y!wh+x!w~-!s<1!w~Wzfy!se'!w~0x!w~%!s,$!u'$!sL'5!{V7z!ut<y!ut1y!ut3z!ut9y!ut1z!u^+y!ut-!s<1!utW{fz!se'!ut0y!ut%!s,$!u'$!sL'5!zrF~Q1{f|!zr9|f{fz!zrHp+01A!zuJ|!wE<{!wE1{!wE3}!wE9|!wE1}!w/+|!wE-!s<1!wEW~f}!se'!wE0|!wE%!s,$U!s,$!sL&5!z90!u8$~!u89}!u81~!tz+}!u8-!s<1!u8Vp+01@f~!sh'!u;0}!u;%!s,$U!s,$!sL&5!yXCp+01CQ1{!xq$!y^8!s@$!tK&!ydLE!ydEmQ1w!tD&!vs6!t?$!vv0p+01B!vc'!s_$!v|,!sB8!w&ZC!ss$!sn-!w0/!s:&Q2T!s0+U!s0'!sX,5!yO-!u1'C!tm/B!u11!sB4!u1ZD!ss$!sn-!u13B!u1+B!u1+B!u1+B!u1'!yEAG!yE&E!yE<E!t[,!yHLI!yHE!vi'E!vM/D!vi1F!sB/E!vi]G!ss$!sn-!vi3E!vi+E!vi+E!vi+E!vi,!th'G!th/F!th]!vL$G!sn-!th3F!th+F!th+F!th+F!th%!xQAK!xQ&I!xQ<I!tY,!xQLM!xQE!vH$I!vH/H!vH]Kp+01J!sn&I!vH6I!vH+I!vH+I!vH+I!vH'!tJWL!ve&!sp$J!tJ6J!tJ+J!tJ+J!tJ+JO1O5!wjAO!wj&M!wj<M!tW,!wjLQ!wjE!v&TN!tu&!uP$L!v&$1Fg016VS2r!sG$O1Q1F!s}&!s6+Q2\g017eS2s!t4C!t&&MO1O8!v:$!sl%!yN%]!s3$!$KG+1KO2S2t!s/$!#Z'2p+01P!#d-@!x51N!x5+N!x5+N!x5+N!x5ES!x5&Q!x5<Q!tc$!uM$!x5LU!x5A!s>%f0Q!wF%P!wF2Q!wF'Q!wALP!wA'!x`$Q!wA/QQ!w3>S!#h;B!td,R!tdUQ!td'!wr$R!td/R!td?T!#f3>!xo1R!xo+R!xo+R!xo+R!xoEW!xo&U!xo<!sz$!t1$S!xoLY!xoI!v|,T!v|UT!v|'V!tt$!v|/U!v|?W!#j1B!tRNU!tR'W!tW$!tR/V!tR?X!#hA<!xN1V!xN+V!xN+V!xN+V!xNE[!xN&Y!xN<Y!t_$!u;$!xNL]!~?K!vjNW!vj'!t_%!vj/Y!vj?[!#l,Ap+01Z!sg?\!#l-:!wQ1Z!wQ+Z!wQ+Z!wQ+Z!wQE_!wQ&]!wQ<!tz$\!uK$!wQLa!wQK!t'%!v#?_!v#I]!v#+]!v#+]!v#+]O1O5f0!sZ2^!sZ+^!sZ+^!sZ+^!v[%!$9y'!#f5%!tb$O1O2Q1mQ1T!$;,,2S2u!v9&!sX/T!sX,!$;Y8!#V'%!sM-W!sM2g018oS2vg01:=S2w!tp&_O!v9$!s5$!sW&1S2x!t'/1lg01;VS2yg01<6S2zQ1Cg01<VS2{!sm/O2O1S2|!$P4$!s<+S2}O2Q1lQ2yQ!sa$Q!s\%!t<'O2S2~O1S30!s_&!tU+31O2S32!tZ&`Q1^Q!sr%`Q30Q2|O!#]]'!#HGBd!z`&b!z`<bp+01ap+01`!z`Lf!#C[C!xe5a!wd%!xS<b!xSIb!xS9Q2vQ!xI+b!xI%!x:2!wM3!sO'!x'$33!x',!s<$S34O2Q!wJ1!s9$!wJ%33!wJ1!uH7c!uHIc!uHFc!uHKc!uH,5!uH,!$h;$36!uH56!uH,5!yjKh!yj&f!yj<fp+01ep+01d!yjLj!yjQ!w$$e!w$If!w$Ff!w$Kf!w$,7!w$,!s<$S38!w$58!w$,7!yH>!tw$g!twFg!twKg!tw,9!tw,!#{r$3:!tw5:!tw,9!xwIl!xw&j!xw<jp+01ip+01h!xwLn!xwQ!vW$i!vWFj!vWKj!vW,;!vW,!s<$S3<!vW5<!vW,;!xN2!tN/k!tNKk!tN,=!tN,!s<$S3>!tN5>!tN,=!w}F20!w}&n!w}<np+01m!xQ$!w}K22!w}G!v-/m!v-Kn!v-,?!v-,!s<$S3@!v-5@!v-,?!||3!t/8o!t/,A!t/,!s<$S3B!t/5B!t/,A!w5E4!w5%22!w5;22p+021!wa$!w5L6!|4J!ug721!ug'!ud+!s9'!ua2!sE+2!sE&!#?h%!sx4!sF&!s&$2!sf63!sfB3!sf,!vlA8!vl&6!vl<6p+025!w@$!vlL:!vlE!uF15!uFB6!uF,g01>1S3C!#4b,Sp+027!sg%C!#u^$p+029!$-v;f0!$-i'!u{$!t&$7i231z!tr$3frQ2ufEO6!st,8!$/l=u!su0!tX$O7Q!tr0T!t7+!tr0:!$#L1!th,!sW$!$u-$7!tc&o!#=2+fB!tj/9!$$:3!sN'!st08!tg7U!t6+!tg0;!#y>1!tg,!sW$:!tg0l!#8z+f?!tg/:!#z+3W!tg2!tM,O7g01>M!#cDB5flushp,2ra!#cQ1,2HHO<!zZ$FQ1`!s?&spO2S3D!s7$2spQ!%+u/dO1S3EO1S3FO2S3GO2S3HO2S3I!sm+Q1^p,1SO2S3J!s5$l!#uY$!$qG9!$qM%7!zo$!s$2S3KO2Q!t4%LO2S3M!t4']Q1^!yv+O!$uI&!z/+2u!s^&O2S3N!ti/!xg+!s[,j!s[7O!s[1l!s[3!wl+!#PV$!#>8'2!sj-P!sj1!$A&%O2S3Q!sm'!$A>,!u_'RO2S3S!sa0!%3x'2S3T!sa&!s:'!vw02>!vY,UO2S3V!s{&WO2S3X!s{/g01?`S3Y!yA$!t%%Z!t%&!s;+Q3!u>$[!uH+\!se/@fS3]!se+!wZ$lQ!s8+!|='x!v10^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!#7g$3IQ3e!#72@@!#72%>!#72;>p+02=p+02<!#72KB!#72C!ti&FQ3MQ3d!trAD!tr&B!tr<Bp+02A!uF$!trLF!trE!ti%FQ3NQ3c!trAH!tr&F!tr<Fp+02E!uF$!trL!$x<D!ti&FQ3OQ3b!trAL!tr&J!tr<Jp+02I!uF$!trL!$t@D!ti&FQ3PQ3a!trAP!tr&N!tr<Np+02M!uF$!trL!$qpD!ti&FQ3SQ3`!trAT!tr&R!tr<Rp+02Q!uF$!trL!$pdD!ti&FQ3XQ3_!trAX!tr&V!tr<Vp+0!#;P$T!trLZ!trE!ti%FQ3\Q3^!trA\!tr&Z!tr<Zp+02Y!uF$!trL^!trE\Q3^g01Ak!#>6g!#=D$!sQ%O2S3fQ1`!s6'Q1J!%=E$3gO2S3hO2p+02B!$T3Q!uM$p+02]!#Ct%\O!#f7%!s0%U!s0'!#F7$\!$}M&!#AI'^!$MdD!t,$O1!$<\+!s8,!$DV,!ss&!$E;8!si4T!si>!$>/8!si4U!si3m!si+!$819!sT$!$81/2^!sI$!sE-!$2;+!sB5!yw$!$$_S2_!tc&!sn+!$'c12!#kg'2!#kg'2!#kg'!sX$!$T9Ip+02b!|I&`!|I<`!tc,!|ILd!|ID!x0+`!yhI_!yh4_!x}6a!yh?`!yh4`!si9!yh=`!yh4`!yh6a!yh<`!yh4a!yL/`!yh1!sB4!yhZb!tc&!sn+!yh3`!yh+`!yh+`!yh+`O!$U5:!t'$!w9?a!w94a!w96b!w9?a!w94a!w96b!w9<a!w94b!vu/a!w91!sB4!w9Zc!tc&!sn+!w93a!w9+a!w9+a!w9+aO!$UnIp+02f!}y&d!}y<d!ta,!}yLh!}yMd!xq?c!xq4c!xq6e!xq?d!xq4d!xq6e!xq<d!xq4e!xU/d!xq1!sB4!xqZf!tc&!sn+!xq3d!xq+d!xq+d!xq+dO!$Va8!t%$!vL?e!vL4e!vL6f!vL<e!vL4f!v0/e!vL1!sB4!vLZg!tc&!sn+!vL3e!vL+e!vL+e!vL+eO!$W9Gp+02j!|=&h!|=<h!t_,!|=Ll!|=Mh!x+?g!x+4g!x+6i!x+<h!x+4i!wh/h!x+1!sB4!x+Zj!tc&!sn+!x+3h!x++h!x++h!x++hO!$Wx6!t#$!u_<i!u_4j!uC/i!u_1!sB4!u_Zk!tc&!sn+!u_3i!u_+i!u_+i!u_+iO!$XDH2n!zc&l!zc<l!t],!zcK30!zcE!w?'l!w?<k!w?4m!v{/l!w?1!sB4!w?Zn!ss$!sn-!w?3l!w?+l!w?+l!w?+lO!$XG72n!tm/m!u11!sB4!u1Z!ss%!sn-!u13m!u1+m!u1+m!u1+mO!$XGF32!yH%30!yH;30!t[,!yHL4!yHE!vi&30!vM/o!vi031!sB-30!vi\32!ss$!sn-!vi230!vi'!s0%U!s0'!sX,!$XG032!th/1!th]3!ss$!sn-!th31!th+1!th+1!th+1O!$XGD36!xQ&4!xQ<4!tY,!xQL8!xQE!vH$4!vH/3!vH]6p+035!sn&4!vH64!vH+4!vH+4!vH+4O!$XG\37!ve&!sp$5!tJ65!tJ+5!tJ+5!tJ+5!$CLC3:!wj&8!wj<8!tW,!wjL<!wjE!v&T9!tu&!uP$7!$XG%!$Sz$39O!$Sz/!s6&!$H~N38!$H~%3:!sg%!yD%]!s3$!$E<=3;!$X/M!tf$!wu%9!wu+9!wu+9!wuE>!wu&<!wu<<!tc$!u?$!wuL@!wuA!s>%!$X/&3;!w32<!w3U;!w3'=!sg%!w3-<!w3?>!$X/K3=!tdU<!td'>!sg%!td-=!td??!$X/K!td$!xo%=!xo+=!xo+=!xoEB!xo&@!xo<@!ta$!u=$!xoLD!xoI!v|,?!v|U?!v|'!vR$@!v|/@!v|?B!$X/l3@!tR'B!tW$!tR/A!tR?C!$X/I3!$t}'3!$t}'3!$t}'3A!xNEF!xN&D!xN<D!t_$!u;$!xNLH!~?K!vjNB!vj'!t_%!vj/D!vj?F!$X/D3E!sg?G!$U-G3!$sZ'3!$sZ'3!$sZ'3E!wQEJ!wQ&H!wQ<!vz$G!uK$!wQLL!wQK!v#$G!v#?J!v#IH!v#+H!v#+H!v#+HO1O5g01C;S3i!#=&B!#ru@!%E%&!s%%kO1S3jO1S3!s0$lO1S3mQ1Lg01DJS3ng01DfS3og01EQS3pQ3m!sa&3mO1S3qO1S3!&6&&J!&0u$3sQ1KO2S3tg01EiS3ug01FNS3vQ1CQ3pQ2yQ1]g01FmS3wQ3mQ3sg01GOS3x!sH$sO2S3yQ3rQ1KQ!s:%!sw%zO<Q2?g01GiS3{O1g01HUS3|Q!s3&I5S3}Q1C!s3%SS3~!s3'J1S40g01JUS41!s;'K@S42g01K_S43Q43g01L?S44g01L_S45!$YB$MJS46!tf+47g01MmS48Q!s<%!th$49O4g01NTS4:O7g01O4Q!t6&Q44O2S4;g01OVf0f2Q3xQ22g01PHS4<O2S4=Q1G!s9&hf0f2O2Q4<O3dg01QT!t2$^f1O3O4S4>i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q3tf0i277__arith!s<$7O4i287liafas!sO%8O>Q2]!yj%g01R3S4?!tH$Cg01RPS4@g01RlS4A!s<%O2S4BQ3mg01SL!yw%1S!z+'!zL-O6S4Cg01TXS4D!sa%Q1^Q1^O4S4EO4S4FO3g01U8S4!$D<$CQ4FO3!|Y%1!#z^$!#V2%g01UUS4HQ1<f0O2S4!&-d%4IQ3VO2O2S4Jf4f1f2f1!sG%KO2i292Hx!}o$9!s+$2Q1=Q4J!}Z0M!}Z1!sQ$!}Z$!|{d3qQ1LQ3nQ3oQ3pQ3qQ!|<-1cO1S4L!yY&MQ3uQ!|21Q3wQ3qQ4L!{l&4LO2!{}'!{r%!{`$Q!{h&Q!{c&Q!{^&Q40!zD,2Q!{J$Q44Q!{@$!z}&!sy$48Q49O4Q4:O7Q4;Q4>!yu%!yi%!y`&4Mf0!yU'!yJ4Q!yE'Q4@Q4B!u+$CQ!xP%NO3Q!xK,N!xK1!$9@+!x=/[!x=%Of6f1Q4K!#6x%!x//O!x/0O!x/:g01V?!wY%!x/,!zc4p,2HLO8!su$Cg01WOS4Pp,1S!w`&QQ1^!zd$Wo!srM]!$@t'g01Y?!s_Q!$=f,g01ZR!u9QQ4P!$>;,!u9$R!u9'[e!tXR!$?{+g01]6!sdR!$>|,g01^E!|]a!$-Q/2FRO2!$EZ$F!v?$O2!t3$_Q!sr&3HWFO!$OQ'!#~E%!%}++2S4S!tt$!&J?+!$FF'9O1S4TO2S4UO2S4V!t#$``p+03V!u,++03U!#^7$5g01anS4W!#]L%V!$FQ325O1S4XO1O1S4YO2S4Z!~#$a!sl$!#=t%c0p+03W!t//V!#^6$5Q!t&+W!t&+XO2S4[!sm$!$DV-k!s^$O1O2!s{$dBp+03X!s{/Wp+030!s{/X!s{'!uk%\Q3r!xg,5g01eT!sP&Y!#fA:3XO1p+02HO7!s~,Y!$E^0!u$$]Q3k!$Q]'3!v1$!t1$fa!s[&Z!t1<Y!t1%I!t1/Z!$Fi52:O1S4^O1S4_O2S4`!vC&!#3s+!$Rn33Y!$Rn+!t]$g!#i'%3[!t]<Z!t]%J!t]/[!t]0!xY%a!tM$q!s\,!uh&i:S4bQ1=Q1Y!s+$GQ1=f0Q1N!sj$Wg01iXS4c!&UJ$4dO2O1S4eO3i2:1bpB012:Q3xQ1=Q4eO2!#F9%^Q1UO2p+03PO6!#FV%!s@+!&L\$T!#Cg$j6S4f!s7%O2dO3O2Q4eO3g01jY!#E:egO1Q3m!#;E/!s=,!#;J+3O1!#B8%g!#;G8!s['!sS+!#D?$!s4%O2S4h!#Dq$Q3y!#;Yh!t%-iQ48Q47!#;aCg!#;a2!#>40mQ2fQ3rO1S4j!up%3sQ1PO2S4k!#>49!uH&Q4jQ1P!uj'PO2!uYd7Q!#F9+PO2!uQDk!#>43@g01kh!#>#%!wd&g01lo!#D6AlQ4EO4!#>_&mQ!s7&O2g01nBQ1V!#5e%]!|e$3\O2S4mQ1^!sG%dS4n!#:}&m!#:l&oGS4o!s6&2O2Q4o!sm,^!sm%]O2!sD$Q22Q!sh+!sK+_!sK%^!sK%3!#Pz@e!#Pz%!%zJ72Q1Bf2g01odS4pQ!s%1!s\&NQ4`O1S4qg020fS4r!#4F%!#4IA!$xS'O2S4sp+03aO2O2O3!sx$]O1S4tQ4rQ3k!uO$g!s]/S4u!sW3aO1S4vQ!tL,q!sW1w!sW3[O1S4x!sW-!#9e3b!tj%y!s`3ZO1S4z!s`'!w;'b!w;%!sO&S4{Q!t++!$XQ,4|O3Q4{n010!s#$20101!#TnI!%~JB1!xv3`!ta%_!xv&S4}g021cS4~g022DS50g023LS51!#86%bg024RS52p+03dg025VS53!w}$4Q1Cp,1S!s0%Q1W!s9'!$G[%!s=&!#8r&!sC%+03`!s@'!x|Aa!x|%S54O1S55O2S56!s`,!w_2a!sQ%7!sG'g!sk/S58!s>'q!s>19!s>'a!s;&!s6&!t++2?Q1CO1O3S5:!&^X+!s$,g0263S5;!s0$7:S5<g028=S5=O4S5>O3S5?g029AS5@g02:IS5A!#W@0!s%d4jO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\Q4_Q3rQ!uW+!s=%]O1S5^O1S5_O4S5!xk$!y|$;QS5aQ2Bg02<YS5bg02=KS5cQ1sg02>SS5dQ5AQ!sg%eQ5_O2S5fO2S5gQ!sr%!yy$50Q!sm'?[S5iQ5_g02@MS5jQ1^O1O4S5k!sO/Q5iQ5gQ!sE-l!sE'@!t?$!uS$mQ1X!uD,!u7%nO1S5oO4S5p!sw1bQ!u,$Q5dQ5eQ5oO2S5qO2S5rQ!sV%s!tO4o!tO/t!sE4r!sE/u!tn-\Q4Y!w+1!td$vO1S5wO1S5xO4S5y!sX01XQ3k!uQ$!sM$zO4S5{!wN+AUS5|g02B]S5}Q5mQ4!#J:$2Q4^!|4%~O3S60Q5}!tM$_Q!s7%1O2S62!t7-m!ti0!t\$63O1S64O4S65!ws2CcS66Q64Q5eO4S67!so1T!so,!sj%8O1S69O4S6:Q2?Q50!}K$6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6Gg02DUS6H!#5A&Q!#Gg$56Q56f7Q4bQ1CQ5!#?%$!#=#$sf0O3pB0123S6I!#A3%!#UG$!#@<1g02E_S6JQ1Cg02F=S6KQ1Cf2O2S6Lf!#@['O4S6M!#@`Gg02F[S6N!s1%G>S6O!tH$3O2S6PQ!s4&!&vk%2S6QO3S6Rg02GaS6SQ6R!#A8Ai2;4__x1!uT$;i2<4__x!#9@$<S6!#`,$!u~'1lf0f!t4$UQ6UO3pB112;!s+$<S6Vf!$w-53!%4~+6W!#S5-!#BS$i2=;!#`6%_de!#`r$=S6XQ4P!wH$!#Qh$mQ1KQ2y!#E9$6YO2S6ZO2S6[O2S6\g02HHS6]Q56Q6[Q3o!#SK'Q56O2S6^Q1!sC&O2S6_O2S6`Q1FQ!s?+!t5/1KO2S6aO2S6bO2S6cO2S6dg02HkS6eQ6^Q6_!s+$cg02IT!s1$^Q3xp-0Q6^O2O3Q3u!vT']Q1Cf0!#Zu&]!s=%g02J:S6fQ1]!#`W$O1i2>1y!sM$>!sS%S6g!zN%!#GA%56O2Q6[Q6bg02JXS6h!t1'!s%/b!t=0!s19b!sS&!s~$g02K>S6i!tg+KaS6jQ1b!tg&4O2i2?1m!sc$?i2@1n!s1$@!vN$T!#I-&TO2Q6ZQ6aQ!tf9m!tfFm!tf/Q!ta'Q6jQ1m!t\,!tW%!tR'K!#a`$Q6YQ1Kg02LES6k!#K4%!s%%2yQ2y!tA:3v!t;&2yf0!zQ%!wA%lQ!#bb+S6mOBOBO<O6S6ng02LjS6oQ54O1S6p!y}'5O2S6qQ6oQ2~O1S6r!s?&30O2S6sg02MOS6tp!#_Z'6uQ!$xj%^!s7&v!s4&4QO!&p^/S6wg02N@S6x!w8$FO2S6y!#_,&TO2S6z!t<'!&sn%1^Q3G!sl3{!t<'!sY$|Q3ng02NhS6}!s}%f1O3pB0000i2A2Ha!v'$AS6~Q!sS$!t1'!s~/12AS70Q!tg%1XO2S71Q!t\+1X!t\+1j!t\272!s|&!tL%1X!tL,!tF&73!tF0!sh0!sF$4!tF&4TO2S75!tF,4T!tF+4U!tF36!tF04T!tF57!tF0!sh0!sF$8!uf'sO2S79!uf-s!uf,t!tF3:!uf1s!tF5;!uf1t!tF3<!tF'eO2S7=!tF-e!tF,f!tF3>!tF1e!tF5?!tF1f!tF3@!tF&6aO2S7A!tF,6a!tF+6b!tF3B!tF06a!tF5C!tF0!sh0!sF$DQ6t!#fd17EQ3TQ!|8,R!tD3Fp-0!s%%!#446CQ24Q3{g02OLS7Gg02P8S7H!#5O$PaS7IQ1CQ3lO2S7JQ!s?$Q!s:%2kO2S7K!s:1!&?]%2!s6'gO2S7LO3S7MO3S7NO3g02QJS7OO2S7P!tK%Q7G!sl03qO2S7Q!s:1mO2S7RQ7LO3O3Q7OO2!#?L&!s7$!#Xf&6JQ1C!s+0!#?C%f7!s<'KQ1Cf5O2S7Sf7!#?b+O4f2!sY@6O2S7T!sY/S7U!s^$1!s^;!sd-4O2S7Vf7!s5&7O2S7WO4f3!tP/O4!#A5&g02R6S7X!#A:8!#]fE^O2S7Yg02RZS7ZQ6Q!#A%%S7[Q2aQ43O1Q!t,W7YQ48Q6P!su+\!suBg02SAS7]!sB;eS7^!sB7f9O6S7_!t\A6N!s+$P!s/'!#D#$1Q1O!zD$!s6%4XO2O3S7`O3Q7Zg02TIS7a!vJ-TO2S7bQ10Q3EO1O3S7c!uU+dO7S7e!vQC!uU9!vhD7Z!u%,2!''2$!tF'fQ!v5::O6S7gO7!ta~!ta%2!%6=$!ta,h!ta;;O6S7i!taE!tJMcO2S7j!tH+k!t$`!y2&QQ7jO3Q6SQ7`!t$+l!t$,!vN]!#Jm&S7m!tXBRQ48Q!z:%7bQ1<O3S7n!sd&O7S7oO8!s$/!#Kf:pB012;!s+$<i2B4__x!#NH$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x!sd%Ei2F4__x!%>z$Fi2G4__p!#L`$Gi2H4__p!#D'$Hi2I4__p!t0%I!#9EA1`!$-8$2S7p!#;P$!s3%qQ1Ff9!sE$lf2Q1lf5!#6P$r!%7n'!#Ki'f9O2S7s!'48$FQ7sf=O!%;i$^!#67$t!#N:+7f8O2S7uQ1lf9f:O2S7vO3S7w!#L_+7u!#='$7u!'3T%!#;g-!s+D!#O3'!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q3LQ3WQ!#u3/1SQ31Q!%dK'+042O1O1S7x!#P644!%KF'S7y!#P6+f@fOp!&,3&Mp!%co&mp+021OA!#PS&J7__sat49!s7$Ji2K!s7%5!#lJ$Ki2L!s7&1!s7$Li2M!s7&!#Q?$Mi2N!s7&3!s7$Ni2O!s7&!zM%Oi2P!s7&!zX%Pi2Q!s7&6!s7$Qi2R!s7&7!s7$Ri2S!s7&8!s7$Si2T!s7&!tx%Ti2U!s7%6!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X5cstr!sW%Xi2Y4cstr!s4$YO4O3O6O8Q1uQ3|!&yL$7zQ7z!y9$GQ1?Q7zO1S7{g02TlS7|!#XS%c!#w=$g02UlS7}Q!#fw$eQ!#fraa!s@&4s!s/'y!s/'u!s/'wQ!#ec-bO1Q!#eJ8Q5;O3Q5<Q5=O4S7~Q5\O2S80Q4_O2O1Q3rO4g02W0S81Q7zf0O2S82O!'#]%g02WRS83f0O1Q7}Q7~Q5_O2O3O2i2Z2bs!~Q$ZO2S84eQ!#i~+Q5>Q5`O4S85eQ4~Q50Q5?Q5hQ6F!#[p%1l!#iT$56O2S8!#<U$`!#[z$!#3\$3S87!#[z$!#3Q/!#u>2!#Ay%Lf1!#Ao%3O2S88O4S89!#[q'!#;Hp48!#?-,!#\/$8:!#[w&!#;H95O6S8;!#;H,!#8UB7Z!#:5%8:Q6RO3!#8R&!#8AG!#89$!#7Q$S8<!#720!'CM&2O2S8=!vN%>!#6v%1!s<%?Q1lf3Q8?!#5c/!#5?6GS8@f0Q1`!xe%!zL%c!v2%A!s:%!#]X-p+03VO!u$%!~M%=S8BQ4PQ86Q1tO2S8CQ6]!s4%Q6pQ6qQ6rQ6sQ6uQ6wQ6yQ6{Q6~Q70Q71Q72Q73Q74Q79Q7:Q7;Q7<Q75Q76Q77Q78Q7=Q7>Q7?Q7@Q7EQ!#LZ,!#:A?C!#K>9rO2S8D!s:'QQ7M!#K3,!sX2R!sa1jO2S8E!s:'KQ7LO3S8FO3S8G!#Kv3S8H!#KyG8!s6&7Tf8!#Ko?!sO+W!sO1!#Kb53!t807Sf8!|g&8O2S8IO4f4!#KX8!#C[]!|M+S8J!#KCf!#L:'8K!#G+Y7g!#DaJ!#JS$Q!#J0+8L!#HJ[7fQ!#GMF!sd;!#HN;<O6S8M!#HNa!#4='!#GL48N!#K3v6P!vw$!#I\'8O!uV;=O6S8P!vW]\!t#;>O6S8Q!t#/!#I{\!#Q@1QQ8:O3O3S8!#n'+!sl?8!#J9$!#J',8S!#J'0!#8jSC!#Im$!#Ie$!#I]&[4__x8!s4$[!#98$!s+$H!s+$Ii2\4__p!#J]$\i2]4__p!#J]$]!#6ZJ!#Hv$2O2S8TQ8=Q1Ff:!#9v%3Q1lf6f7O2S8U!#In5:O2S8V!'ZL$FQ8Vf>O2Q!#IA&f6f9O2fA!sW&]!#J+&8WfC!sk-Q1lf8Q7vO2S8!#eD%8X!#IoV!#IuT[!#I{4!s+$\!s+$]!#<7'o!#<7$40!#<7$Y!uC$!#J,&0O1O1S8ZQ1jO2S8[!#Jc?8Z!#JT50!#JT'8\!#=20of>fMp!&S~&Kp+01_p+01op+03!#=r%E!#=T,J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$X!s+$YO3S8]O6Q1`Q7}Q5>!$$V$8^!s4'gO2S8!s9$`!#ED3hO4S8a!#ED-kQ6E!#?&N!#>v-!#?6-!#?&8Q!#>mDkO2S8b!s:&8E!#>2%cO3S8dQ7OO2S8e!#>3-f!#>17!#=/&!#=j24!s6&88!#=$-S8g!#=m74!sz84Q7VO4S8h!#=k2S8i!#GdC!#a^C!#a1C!#;N>!#7786O6S8jO7S8k!#;ls7O6S8lO7S8m!t&'g02XOS8n!#8CT6RQ6SQ7Y!#7U&6S8o!#7M_!#7,&!z;57pQ7q!#5z+5O2S8pf6O2S8!s=$8p!#CB$r!#Xc+4!sL%s!$A%%2Y3S8t!#5%$S8u!#5DW!#5+%!#W{'!#4;/!#3n-!#3i&!#3d$O:!ur$!#3Uw!$Zl&CQ!#3I+!$2G%2S8vO3O1S8w!#3P3kO4S8x!#3P-lQ6D!#Qn%!#Qa$!t#'f0!v`$O!#^U$3S8y!#3w|!#<A5!#3}2!#q7&8b!#Ka0!#3i&!#3fO5!#Iy&Vf5!#3f-z!#JUE!sj,7SO4!sf/!#JPF!#I{D!#IN\fQ8l!#H0u8O6S8{!#EX__!sd-!#3xV8!#3x4|!#DIg!#D//!zJ<!#CR&!#44%6O2S8}f7!#C0%}f9!#Ba%_!#f4$!#48&5Q8UO2S8~!$MA$!#44&!#BUc!#e@28Y!#4FB!#A6/!#A1'3cO=!vH$!#4Px8CQ8]O6!#4X,_Q!#4H%90!#4H3lO4S91!#4H-pQ6CQ!$<C-[Q3rQ57Q57f:!$<C&7!w2$!$<C$y!$<C,92!$<C%6TQ6Vf0!$IU%cO1!$MI,!us-=S93Q4PQ57!$7|$94Q6]!s4%!#`8'!#APA!#AE/MO3S95!#Y7:JQ8FO3S96!#}cN7V!#AC/97f2!s5/8f1Q8gO4S9!#aSD!#@KZ8j!#V9GPg02YPS9:!s4$!#b-$8O2S9;!#yl&oO2S9<O3S9=!#Vb29>O7S9?!#T~e6Q!tK'4O2S9@!t8%9=!t8+A!u}D[!#USv!#Zh$9@!tV+BQ8lO7S9C!t<,o!#55a!#B1<!#PK$0O2S9DQ1Ff5!#dN&Q1mf4!wa&E!&/b&9F!#t+%lf3f!ve$GQ1mf5!sN&H!#tJ'!sB$I!#QT+6O2S9J!#5q'!#t;$!$wq%7r!#QJJ!#BrF8AQ3Q!$nT+!#f+%!~M4fAp+01Bp+03Rp+03S!#f/$;!~c/!#p:+!#p2-7{Q!#o}2!#mG&mO2S9KQ!+>^$Q3rO4Q!#mx+Q!#ms0o!#ms$!w_$ZO2S9L!#5[3pO4S9M!#5[-sQ6B!#mm27O2S9!{H$1`!#5L$!#mm&9O!#5L%8<Q8@!v:$!v,;p!#h}59PQ4PQ9N!#h}$9QQ6]!s4%!#5YA8e!#58&P!#4z=!#4P$8!#AZEK!#4M~Q6QQ!#3|5R!#ayj6P!#3n3S!#CzCJ!#B;\!#Cz/!#^v-!#NIrq!#34-2Q!#3&'!#3#'4f2O2Q9HO2S9TQ8p!#AJ%!~a08~!#],%~!~a~!{U:b!~aIS9U!#ZF/oO2S9V!s4'rO2S9WO2S9X!}u4sO4S9Y!}u/tQ6A!$U40!#>H'N!#p#29Z!|?,M!#=Ye!#:Z+!#TM$!x~G!tt&9DQ8T!#FG+2f3O2S9[!#FF?!wn+!#BK7!wA$3S!$oz%!w2&!#DI+9V!#DI'\!vu4tO4S9]!vu/uQ6@!#5l%9NQ8y!#|;6!#B{1EQ7NO3S9^!w=4_!w=+!#|ED!#4ID!~%`!#|4-!#LP&!#{[R!u|07q!#=5%!x/$`Q1FQ8=f5!#Kl-3Q8sO2!#KiE!#{j7!}3%!|~?!|t'7!xh09QQ!|u$!xp,W!xp+a!xp4uO4S9b!xp/yQ6?!#J;/aQ3rQ59Q59f6!#J;&9!uY$!#J;$w!#J;+!}G,!$&P3KQ1Cf1O2S9c!$xmH6PQ6S!$CY+!wsAS9d!t`+f0!t_%1!s>$ef0!$mj+!&kb$9fO1!vQ04PQ59Q6[O2Q6]!s1%!u@=!u6-!#F8p7Z!$F?,9!#yABP!#r7/S9hO7S9i!{J+9i!{FC!vN$!#T#&0O2S9jQ1]f0!#@1%k!#9R$7pQ1]f1!#9I212;f0Q9fp+03Q!#OU0!#CpL80Q4Y!#CeEx!#Ce0!{&4yO4eS9l!{&-{Q6>!{&0]Q3kQ58Q58f8!{&'8!{&-u!{&49dQ!yR%g!yR1m!yR68!$d+3kO1S9nO2O2S9o!ym&8Q9o!#6M/!ypU9g!#5YZ!#\o83O6S9p!z$H!$DL'0Q1:O1!$2z'S9qO7S9r!tg,]!u1;9qO7!#6vI!#6j&9jQ1Ff2!zB&!+O#%FQ8TQ1]f2!s8&!#6L9G!$3%,9mO2Q9mp+01^p+03T!#;u0!zrP!#KY&k!zr?z!zrB{!zr$s!zr,62Q6=!$nm>!#@IDg02Z3S9t!#4+T!$#M'!%P,%KO2O3S9uQ!$TR-!#IxI!si&UO2S9v!#I#$!#5,'O7S9w!#4R+!txe5~O2S9xO3S9y!$%f,!tT'4_O2S9z!zk-{!#L6J!sz$|!$&b/!sz&T!v;%}!uJ+!#D/Ng02ZWS9~!#IO%0!w2$S:0f!&_U'f1!v[%:!$jh$2S:2Q!sV+1!uh%:3!#JH$4_!sH%4!#JZ'!sE%5!sR%4TO2S:6!$<>8f0!#c\/f6O3S:!#?11!tE&!#Hp&mO2S:8!t2$!s<-\O2S:9!tZ+!$&t%Q:9!t[&;!s4$8!vW%2!{r562O4!#?g,65Q6<!#7c/!%E6,aO1!s0,f;!#Tn&!sB,!$uV'!$Ex&!#c@,:<!#8&2!$>w'!#7z/S:=Q4P!s|-6[O2S:>Q6]!s;0!#GB2!#G?0g02[1S:?!s1&Z!yR$c!$CB&:@Q8EO3Q7M!#p~H6L!#br-!$z</:A!$;S^g02\;S:B!{J&!#`e%7O2S:C!$6p%!#m3&S:D!#Tw`!#9@4d!#9@-:E!#:|Y!#aJE:C!t4+F!#;T:4O6S:GO7S:H!#A~/!#JJO!#JD-!zH%V!$|x$!%74$:I!#:j%fO2S:J!#`d+3O2S:Kf4!#;#$9`Q1]f3!#BU%S:L!#JVEG!#]+-!{@'f2p!%OC%3VO6!#;:X9K!#C-G64!#_m1:M!~I45O4S:N!~L/7Q6;!|W4!#;@R!xpA!{C,QO3S:O!{;2P!z4Z:G!{UBQ!#;B2:Q!t9+!#LiF!$E#':R!zA[:IQ1Ff3Q1`!+r-%:SO2S:!#W$%f2f3O3S:U!ynD!zb$!#6P$2S:V!y{8VO5S:W!#97/!y<%!#8v$64O2!#9%&eO2O3S:!#[-367!#8Y0!%2g'!#8^/!%U&/!#XV+9!#8\%!%>v+!}9'!sI+!#I[:!#tg'!#IR3!ss+!#P+&!s7-!#Xj5!#tj79^!$N&4:Y!#t>@!#t/-:Z!#tM-!$6c588O4O4S:[!#QPY9gQ9>!#e|g7jQ:C!#e|2:!#_8D!$6VZ:FQ8j!u0-!#7U&!#ez[!#r12FQ9j!#C2'1mf3!#qU$:]!#q}&:^!#q},2O!#f<%!#qf%_f7O2S:_!sn$IQ1]f4!#esD!#em=!#[Z%!#ed4!|$%!#[i,!#eb49!#8K\T!#8KE9!#L_@6:O4eg02\^!~:%O2S:`O6!s$=g02]?S:a!sk/!%>~%`Q6GO3O4S:beQ:bg02^FS:c!sB$!tC'cQ7~O3S:d!s[&6:!s/'!%?m&!%@='!%@p+!%Ah%Q!%B;+!%Bv'!%CF'!%Cn'!%DO'!%E2'!%EZ'!%F4'`!#4n&!$dS6S:e!s1,ff0O4Q!ue+cQ7~Q:fO4S:geQ:gg02_TS:h!wA$!%^D&fQ1MO2S:i!,%p9!sJ&QO2S:jQ1SO3S:k!sG6UO2S:lQ4eO3S:m!sG6\O2S:nQ1N!wP$!#4n$oQ3nO2S:pO2S:q!%`5$]Q:hQ:kQ:qp+03Y!s4$mQ:pf7!s1$oQ3np!%fv$L!$7:$!&FB$!t<%!u=$Q!$iF'f!$iFbb!s@'!%Q:-6W!$+b$1!%Pp6!&_1%!sD$9m!s/'fQ!$ij-c!$ijI:rQ5mO2!wY1:j!uY&:rQ5\!sD4l!sD-!%M/$YO1Q5jQ4d!#JR$s!sY4n!sY-e!sD&3n!#M~$O2S:teQ:teg02_oQ:r!vv%24Q4A!#Ip$a7S:uO2S:vQ!%zr$:uQ1KQ5mO4Q24Q!s=0PQ5\!s=6TQ:s!s=6[Q5eO4Q2?Q:v!{e,S:wO3S:xeS:yQ:xQ:hQ1FQ3JQ1!+]}$1!,8_=!s%~!s%[;O1!s$SS:zO1S:{!sPE!s$?S:|O1S:}O2S:~O2S;0!y&$!$Vj'WO2S;1Q1]Q1WQ!sM$;2O2S;!yQ%FQ3f!w8$!|P&3sO2S;4O2S;5!sG'T!sc$!|c'!si%6O2S;7!t8/!{x%2S;8Q1]!#4f$1JQ!uY$;9O2S;:O2S;;!tk1!%[Z@!,>&$2S;<O1S;=O2S;>O2S;?Q1]Q;>!y9&:|!u}$;@O2S;AO2S;B!t33!~;2!|Q%;CO2S;D!sr$CQ!se%EO2S;F!se1g!t\/S;GO2S;H!s\$G!uX${O1S;IO2S;JO2S;K!sd1q!sd1LO2S;M!sd$L!tB&NO2S;!';}0!#3f$!tu&P!wE$!s8'Q!vk%QO2S;R!wh'QQ1!#Ed,!wh%SO2S;T!#7@$;UO2S;VO2S;!x}$XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^Q:hQ3JQ:~!#hqa!#E9=pO7S;_!#C2+g!#g1HS;`!#Bu&FQ9jf!v?$aQ7p!#fp4S;bf0Q3Lp,!'xC$UO3!#KV0!uQx!#j_A!#du$!$/7+;cO7S;d!#OqK!%oK'!xR%e!sn+f!#jiO1Ff1Q1`Q:0!#F7$;gO2S;h!#W5$!t%%i!#jb73J!vm:O4S;jQ:hQ;3Q;]!s/$1Q;2!#M,5!$&_,!${gx8:!#v=0;k!#~10!#L@V!#f|$!$|S+!wvH!#wn$:O!#UK&8S;l!$#Pa1F!#Tm$0O2f3!#K3$:5!s0'1^Q1V!$+u%;m!#or;!$#@23H!%{,-spp+01Yp,4HK48!#[m0!x<3!$/rP!#Y0YP!|@2n!x9E!$+n,!#[S@OQ48Q!|T+O8S;o!#`mYFf2Q1`f0!$6j&8=Q1]Q;m!|\$!#YIC3D!wE6FR0!$>80O4!|f$5Q;\Q:hQ3fQ;4!#Wc%;`Q!#5E$h!#=`&fz!#5F~!#5FJ!x+%!#re%g!%BH'!|PK!#5H%!&$8&!#5:Vf0!tG%!#y-%3s!#of5!wI$f!vX;O4S;p!w@$7Q;[!w@$TQ;6!w@3!$U/,+01A!wD~!wDM!#t\&9vO3S;q!|X2rO7S;s!wP+!#9:Y!#th$!$v&&S;tO2S;uQ!#97:T!vE?O4S;v!w1$;Q;Z!s/$8Q;:!v\y7\Q9p!#[v-g!uvRQ9Df1O2!#?d7!$#V'e!#CA%f!#CS$w!s:$p+03Y!uq1S;x!#;s5!#sM3b?S;y!s1&!%eK$oO2S;z!#sH%N!$eHP3Q6L!$dy7!#a|$!vwZ8;!#;^Aj!#rZ39!#rZ-;{!#b^g!#tm$29O2S;|!$Ig+:!tQ&9<!t@-}!t>`!#>#$;|!su+~!#CWT;9!%Q>+<0!$?;e!#lZ$]f2Q4UO!$Iu+2!zq$:]O2!#s_';9!#bb9!#>p:4S!#bV3f!#bV$e!$?3$!#sj%!$#$/!#:\%BQ;Y!s/$?Q;AQ6oQ;<O1S<!#3Q$^Q;=O2S<2!${v~!s%$!${1,!$y_~!$y_+!$x}D!$xC+Q7mO!$wP~8qQ8!%nj&8sO2S<3!#hRX!s+$!$vp9!%'|4!'s2'S<4!$w4/Pp!+OC&b!$w4~!#qZ81CQ!$J{,!#q74!$t<3S!$t</<5O4!$&m1!s^98z!%d8:!#6]RlQ7d!$rGE!#pVDl!#4UIR!#4U,@O2S<6!#4X'7O!$r;d!wW5!$Wi,0Q9G!$Wi+9!$KO'GQ7rO3Q1]Q9G!td&8!z}RD!#5#'3Z!%WY13!+26$<9!#]+5!+2g+<:!{,-|p!%WM&e!#pn1!#5O$FQ;X!s/$DQ;E!#Dk%!z=&!$VQ{!#3N$!$9HL!$VQ&!~x$9[!#L$<!$V<'f!#|d-D!#8E$!$AE/!}'+!xU3!}'-!$orD!$n$D!$m=D!$l#,!zu`!$k{=Ff4Q!#xS&9[!#xM$:_Q!zXT!#6W+;w!$jU3e!wA6p!+jK%!#<h$Y!z?8KQ;W!s/$HQ;Jp!+L4$!#G~_!$Hw,!#@uLI!#Ok+!#K4T]f0!$I0']f1!st$!#HJ?<9O2Q<9p+03W!#K13<;!v,$OQ;V!s/$MQ;N!#O<11]!#f@+!~q&<Q1tO2Q<<p+03T!#OM~!#OM,9h!#S9P!#7H'!w'U!$T\$!v|$@!v|<Q1^Q<<!u};O4S<=!vq$RQ;U!s/$PQ;Q!#<n2!$/D1:?!s+$@Q7K!$@[A!$@4D!$?DD!$=--g!$5i]8>Q8T!~7@G!}}$p!#Or0f5!}_%!#[#/!#6=%!vO$TQ3nQ:hQ3QQ;S!#Vj2R!~W1!#PX1<>!#6s-!#4S2!$34,!$2C[!z@@4iQ7ZQ9;!#>b'?!$0f0!#@|S9>O7S<@!x@D!$2y~Q!%5r/;fO!$qwhB!%4@=!#rk$!&_\$f3O2!$CV%f6Q!$~,,4f3!$r+%!$r%&]!%Ay&<Af:!~%%5!#bd6!#:-U!s+$I!#:4'4V!#Om;!$mh0!#:9,V!{]%<!#350!$+3,!s$1!#ul-g02cQS<B!$+C%g!$+Cbc!s@&;>!s/'!ss&Q;G!s/'L!$'w/d!$'wI<CQ5XO2S<D!wF$Q<D!wG$!$H]$!#x3'<BQ<CQ5YO2S<E!sO&E!sO>ZO2S<!&=B%<FQ3s!sO;[O2S<!-1g%<G!sx>]O2S<H!sO&H!#W%$!sO8^O2S<!&z#%<IQ;@!sO;nO2S<!--Y%<J!sO>vO2S<K!sO&K!#>U$!sO8wO2S<L!sO&L!sx=63O2S<M!sO&M!uC=68O2S<N!sO&N!v='!$/P+!s$1S<OeQ<Oeg02dUQ<C!$/Y%3vQ1CO2S<PQ4D!&Dj%5XQ:}O4S<QQ24Q!s@0Y!s@&R!s@4ZQ3sO4S<S!s@4[!sZ&T!s@4]Q;9O4S<U!s@4^Q;@O4S<V!s@4n!s@&W!s@4vQ;IO4S<X!s@4w!sZ&Y!s@363!tP&Z!s@48!u+&[Q2?Q<PO1S<\!|@7O3S<!z>$^eQ<^!#:O$eQ3neg02e^!~B&h!~Bcd!s@'!$,?@e!#O9&!$7x=e!sD/g!s_/!s;'q!s;7a!s8&!#3?FQ<\O2S<_eS<`Q<_Q:hg02fgS<!$=a&g!v6&i!v6ce!v67<:!uu>f!uu-<!&d7&<<!u]0f!#5vJbQ4Dg02goS<cQ22Q61Q2BO4S<dO4S<eQ1FQ!uj-!sU$Q!sP&0!sP&fO4S<g!sP>!&\n'1XO3S<hQ4<O4S<iO4S<j!s^D1X!$97&Z!#Im$kO3S<l!sk&mO4S<n!tKEY!&^;$<o!s^&pO4S<q!s^BmQ1XQ4YO3S<r!s^&sO4S<t!s^D!t>+u!s^&vO4S<w!$1z$<xO2S<yO2S<zO2S<{O2S<|O2Q:h!#5v%4`O2S<}!#?@$!yK,!$ey$tO2S<!$2/b!$1h,!#joE!#tm+zO3S=0!#E#&=1!#LDO;a!uV&!$i>$_O2S=2O2S=3!#LK7!#wo1CO3S=!#Wx/S=5!u}cs!u}I!$nF$!$}/+=6!uoQuQ1`Q:!$a0$S=7!ue9T!ue58!#B|2!$9N'lQ7}Q<b!$ko$=!$ko$S=:O2S=;!yN&=9!yH-=<O2eg02i5S==Q<bQ61O2eQ22p-0Q4G!z|&<dO3g02j:S=>!{E0?!sG-S=?O4Q!sl%=?O2!&uX0eQ<eeS=@Q:hQ<gQ<|!{=-\O!#GT%p,1S!tk/A!{5~!{55!$rD+!z|X:6!$$H:!$:A'WO3S=B!x'/!uWc!$9P+!z:ShQ!z/;J!t}0C!|i1D!z,9mO2S=E!$rU%!z#'E!x:/FO2e!y4&60!yz7fO3Q!yu;fO3S=G!yu,G!yu6ge!yr$jQ<{!yr$FQ!#6%$4]!$jx&=H!u1&!#9k$2S=IQ!'KI%2k>S=J!tK+4q!$XP$4<O3S=KO2S=L!#g9+!$A_n;rO7S=M!#RV+!sP9=1!$+xI!%U0%!uT$NO3S=O!#4Q/!{CE!se$FQ9jQ;!w~$PQ1FQ=3!xB%f!':l%=Q!%2C8!#4X02S=R!yT1SQ:hQ=IQ=K!vl&!vi3!#q6%!vn+!#6}@zQ7ZQ=N!uR&!uN;Q=I!'2'&!s+$8S=Tg02l>S=U!x`,`Q3rQ!#90~!#90/!wv%=0Q49O3S=V!wk1!#9;T1lQ=2Q1K!|}&!~75Q!#9'0S=W!wH&3og02mMS=X!&^:&!'Nj%!'Dk,!{g$Y!'7Y+=XQ2yQ1`g02mgS=Z!s`+!sX'4hQ!'NnkiQ7Z!'NfE=Y!'7X2S=[!'N/+4`!'N$-1lQ4`Q6YO2S=\!~z%]fMf1g02nIS=^!s[-HQ1<f1O2S=_O2S=`Q1]Q=_Q=\O2S=a!#Qx$!s<+!s~%!'Hb$O2S=bQ6eQ=`Q=a!sJ4!&nz,KO1S=cO2S=dO2Q6fQ=`O1!&su=6g!tP$_!&oN%!tg%eQ=\Q=d!&qa9lQ!&qaDl!sS&!&qa5l!&qa8S=f!vB$`!'TW&`O2Q6YQ=cQ6m!&pl$f0O4S=gQ=bQ6o!#O=2i!$UV%=hO1S=i!#9L%2yQ!s7%jO2S=k!$,Ap!uK&!zQ3!$F][!zz@=0Q!%5kMQQ48Q=V!#7P'S=!&Zy`!$Bz$!$yP+=m!tOG;q!tO-n!#z;O!#>V%lf!&Nz$S=o!%%B$]f1Q1lQ=o!|$-!#d:$`!&IF%=q!$4x$:1!sD%r!#cz4f0!}B&AO2S=s!#9a'f?O3S=t!#53,!$,lqi2^3Hx!#3b$^O!'Z1/O8!#d2,!#H/-!#;k$!&ZK&!sD$!#?Q%Q!#?L,1NQ=:O1g02o0S=vQ1VQ1X!&RU%!#?c%!v,%we!#AP1<hO4S=x!#A{4i!#A{=iO3S=y!#A{+y!#A{2S=zeQ<j!#A~$nQ<z!#A~%!#Hu%]!#C`'!#Q1'<k!#9g%O2S={!sR'X!s>$S=|!ui54t!%AB$!#B7$}O2S=~!#B7^!#ApD!#IoE=!$Tp&S>0!#BEO!u]$>1!%cL%!#BBP!#B7$!vy%=QO2S>!%=j+!vu-!{o/Q!#B,1>3Q:hQ=|Q=}!#B,f=NQ7ZQ>1!#<XC|!#B,1>4Q!#B$-!'X8$!#Nwj>0!#AEHS>5!#NP+>!#A85S>6Q!#V#1>7!#Cu~!#Cu4OQ9<O3S>8!#CufQQ1o!#CuK>9!#Cu'Q!#Cp-k!#Cp1oO2S>:!#Cp4Q!#Ck9kQ1o!'2M&!sb$;!#Cvh9<!zDC>:!#Cv3><!#Cv,]!#Cv2]Q9nO2S>=O2O2S>>fMf1Q!#Cq+]!#A~$>?!#C,%>=O2S>@!#7d$!s<+!so%1o!#:e%>AQ6eQ>?Q>@!sJ4!#B8,oO1S>BO2S>C!#Cg$>?!#CgH=eQ>=Q>C!#C\_=f!v+$]!#C'&]O2Q9nQ>BQ!'5lM6l!x[&>;O<!#Ca,>DQ>AQ=iQ!#C/~!#C/~!#C/$O!#Aa0>E!#AaF>8!#Aa+>F!#Z$+!#Al[1XO2S>Gf1O2S>H!#Ao'>G!z0-IQ!#AT6Q!#A8~!s+$!#A1>!#:d%u!#[A+9!#:b-Q1FQ!#>K61NQ=uO1Q!#A1$<k!%X|%!#A1->J!#A13lO4S>K!#A14m!#A1=mO3S>L!#A1'>L!#A13>MeQ<n!#A1$qQ<y!#A10aO2Q<~O2S>N!#36&Y!%Qh$>O!#@s5v!#\+,>PO2S>Q!#@s~!#@sG!%W@2YO2S>RO3S>S!{\+TQ=6O7S>U!#@OR!#l$$!sy$VO2S>WQ=7O2S>X!#@M?YQ:hQ>OQ>P!#@Mf>RQ7ZQ9x!#9/CO!#@M2Z!#@M/!'nu$!#@MkT!#@MJ[!#@M,W!#@M6\!#@M3]!#@M~!#@M3>S!#]D$>^!#o\0>_!#@PX>V!#]G+S>`!#@SEaQ!#Zq/a!#=y2a!#Zq$>b!#3B$c!#=y1a!#=y%d!#=y&bO2S>!,;]%!s<+!so%!#Q`'>fQ6eQ>dQ>e!sJ3=cO2S>g!#=i%d!#=iLbQ>g!#=ica!zi$!#=i$a!#Yn8>hQ>f!#=3~!#=3~!#=3'>S!#Y<S>^!#=0,i!#=0e!#52$j!#Wv/>j!y<-k!#=,~!#=,_!#<}$!u7%lO2Q=!&hj%!#:X61NQ>l!#=$'5~!%Zj%S>m!#='/n!#='3oO4S>o!#='4p!#='=pO3S>p!#='+p!#='4qeQ<q!#='$tQ<x!#='0[O2S>r!~8$Z!#W'&>s!sG'X!ui&t!#=65x!#=6-uO2S>v!#r<ycO7S>w!#=UB!#VuB!{h%!#q{XgO2S>x!x_$2Q1`Q>V!#qq7!#xB+2S>y!sr$!#6u'zQ:hQ>tQ>u!#Vem!'b_BQ>t!#=>2{!#=>/[!#=>'Q>5Q>6Q!#|H0S>|!#;dbd!#U3Q!#;d$}!#U3]hQ!#U3+!#r&>!#}'0>~!#;^0[!#;^2[!#;^$?!%s&$?1p+02m!#;a/[!#;a$?2!#;#%?0O2S?!/8|%!s<+!sr%!#5K'?4Q6eQ?2Q?3!sJ3=cO2S?5!#;a$?2!#;aK?0Q?5!#;ac[!y4$!#;a$[!#;a8?6Q?4!#;a~!#;aj!#QAI!%yX+S?7!$#4C!#lxG9u!sz-8!#<$R!#Qv1!yJ+9Q1FQ!#l^&!%z`$!sB+:!#le7=sp,1Sf?O3S?!&Ck-!#<=~!#<=@E!#TX$?<O2S?=!}j'E!#9h$?>!#RU,!#9u61NQ?<!#<S'4Y!#RU5??!#<P3rO4S?@!#<P4s!#<P=sO3S?A!#<P'?A!#<P3?BeQ<t!#<P$w!$]$%!#<P+ZO2Q=AO2S?C!#>p:4z!#<:,?DO2S?E!#<:^!#;s,!#Q=H>xQ!#Pu1!#:]1?F!#Pu%?DQ!#OQ1Z!#99,[Q>\!#992?G!#99l!#M<RhQ!#M%8!#8I0?H!#8I0Z!#8I2Z!#8I%I!yn%J!#8I4Z!#8I%K!#8I&IO2S?L!#8I%K!#7},Z!}}-MQ6eQ?KQ?L!sJ3!#8I$N!#8I%K!#8ILIQ?N!#8IcZ!xD$!#8I$Z!#8I9OQ?M!#8I~!#8IS!#Ki,!#6gQ>kQ!#646Q!#6#~!#6#I?>O2Q=F!#K3??>O1Q!#J{0?P!#5Q3uO4S?Q!#5Q4v!#5Q=vO3S?R!#5Q+R!#5Q4SeQ<we!$by3g02oPS?T!s~/!$[Z$!t%$O2S?UQ<dQ24Q?UQ<f!s/'i!s/'m!s/'p!s/'s!s/'vQ2?Q?U!%lR-S?V!s,%WO4S?XeQ?Xg030YS?Yp,2fxQ1wg031eS?ZQ5wQ24Q22Q2B!s/[?Q22!%my2S?[Q24Q1?Q:uO1Q81Q:uQ5_!$Ue%!s<1o!s<8x!s<8z!s<764!s<89!$rg$!s<&!tp1S?\Q:wQ<]Q?Wp+03jQ!$Xf[!%kg'!$[v@g!$[vEg!$[v6g!$[v6g!$[v3g!$Y?;S?]Q5;!$Y@$Q1z!+Ga%hQ1|g0335S?^Q5jQ1}O1S?_Q24!w/$A!,YZ%!s4+!/4j'?`!s<&:s!sE,3jO1S?a!s7-kO1S?b!s7-lO1S?c!s7-mO1S?d!s7-qO1S?e!s7'm!s/'\!s/&69!s/%g034>S?f!+7A%2S?g!s?+5FQ1XQ?fQ5z!%nP$2S?h!sf'4!t:,5F!uS/5G!s40H!s40I!s4,e!s=-K!sK0L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40WO1Q2!{i&3!s$KS?i!s?9Q24g036NS?jg037TS?kQ!+?p'69!%q@$?jQ!s=%!+<\$?g!s=2!+@F%q!s=0!+>u'dQ5x!x&%!sE1!+>b$?h!s\3!+CY$f!%rL$?j!#5_0lO3S?mQ2fQ68O1S?nQ!$hK$!$k6'!$j}'!$jl'!$j['!$jJ'!$j9'!$j$'!$io'!$i^'!$iM'<[Q!$iV12gQ;@!u+%!s=0!$%2%!sB8k!s=83j!s=9!sT:l!s=9m!s=9q!s=9r!s=84!tX95B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=%!$qY:!s$cS?o!tA$cQ61!s/'0!s/&<h!s/'l!s/'!sS'<r!s/'uQ2?Q<c!~f1pO!#4k$!#BR%<cO2S?qQ!$j'$!t1%61O!#3I$qO1S?rO3Q?p!sX&!s%%:uQ1CO2S?sQ3vO2S?tQ:uO2S?uQ4DQ!s4$!s/$sQ3vQ4D!sV%!+JJ$O4!#R1$!#5x'!sYDY!sY+4!sYH\Q1XO4!$@X$5z!sYJ!t4,5x!tgJ!t4%!sY$o!t4K_!sY+_!w%&!#:'/S?vO3O9S?wQ:fQ3xQ4Ag038ZS?xQ3|!&4-$2S?y!t+$!s9+Q!sU$O4S?zO2Q1GQ?yg039cS?{Q1wQ!#FY$4<Q?[Q?\g03:dS?|Q1z!#C}%!#B|$?]O2S?}Q?WO5Q!&5B&8Q?zO3dQ4=g03<0S?~Q16f0O1Q16f1O1Q1!&-~$6f2O1f1f0!&9I'4H!&<3%!s/$1O2O3S@0!#Mb$!sI,!%X]$!s/$0O!&:-&6f3O1!sA$!$my%S@1Q@!s\%6f4O1!t$$!sB&g03<N!,&;%3f0n20!#KN&12!s-%0i2_2b!#Mf$_i2`2b!'H<$`!s+$@S@2Q!uM4@!+}G$_!s+$`!s+$@S@3f0Q1<Q1{Q1NQ1zO1S@4!$<M&!w@&!uM$!sK%!uO$Q1<Q@4O2O3dO4i2a1HpB212aS@5f4!0Im$f0OL!+fa-g03=2S@6!$zK%k!$zKbgQ!#HcGh!#HcEh!#Hc6h!#Hc6h!#Hc3h!$z|I@7g03>7S@8Q?wO1S@9!yl%FQ21!#RD%!0Bk$3?;S@:g03@CQ:wg03AKO2S@;Q@!%-:$2BO3S@<!w\$!+e\,m!zK'=!#U/,0!w>%BNS@!#RP&iQ@7Q?wO4!+k94k!#JV%iQ1|O5S@?!+k<-NQ7}Q!u;$CRS@@!u;&AO2O1g03DTS@BQ@7!se$g03E[S@C!sJ&!-9Z+!#[M$!z^$1O!,X90!y-+l!y-ch!y-7=j!xm>i!xm7i!xm7i!xm4i!xmKEQ!x`0!x/5!-]?%S@F!x/2Q!x&+jQ@E!x&:!-^{%3!-^{$S@G!x&5EQ!wu%Q@BQ@E!sv&!wc9!+qQ@m!t:&!/eE$S@H!+qT0!+qG7kQ4qQ!+q:J!-^q'!&C;$i!ti$3Q!+q/7!sR$!sL0!+p|6!sL5!+pq?j!tI4!+pf3j!sv0S@I!sy$|O!,F4J!/h87S@J!|-,f0!|&3n!|&cj!|&7!wF5k!#62Ek!|C7k!|C7k!|C4k!|CKK!|CB4!,o6%S@L!|C<lQ@K!|C:!,pr%3!,pr$S@M!|C5K!|C/K!sv&!|C3!wk0o!wkck!wkIl!wkFl!wk7l!wk7l!wk4l!wkKNQ@9f1!wk51!#AX%!wq&1!wq'O!wq<mQ@N!wq:o!wq&m!wq&P!wq+1!wq'N!wq/N!sv&!wq1!#5-?41!t2&!/pF$S@Q!#5-Eo!#5-N!-hI'O2S@R!tp$!#51>!-hb$@S!sO0!#546!sO&T!sO0!#57?n!tR%U!sX0!#5:3n!#5:$!sG&S@V!#5:P43!#5:8W!#5:/!|G'41!|Gc!&Ro&@R!s/'U!s/'!sr'@T!{J0n!{JKXQ@9f3!{J86!{J-!,v'%S@Y!{J;40!ud&2!udcn!s@'!z2Ao!#3,Eo!#3,6o!#3,6o!#3,3o!vaKZ!~894!,zU%4!,zU$S@[!}++4!~8'Z!~8/Z!sS%!~84!w_47!w_-5!w_'\!w_<1!w_&3!w_co!w_78\!wF=!+$^$!sD&8Z!w:2!+#}$!w:/40!w:K]!w::3!w:&!,1Y$S@^!w:+5!w:']!w:/]!sS%!w:0!#6J@5!t0&!sV%S@_!#6JD43!#6J<7yO!#3&$!#6-57x!s@0!#5w5!+O6$!sL0!#5t>4!#EP&!sU,!#5q242!sv0S@`!#5qQ!z[$S@a!#5t4b!#5t/!{:29!{:$@aO3S@c!{1<4!{1&6!{1b42!{17<4!{1>3!#3Q5!s;$!#3Q2!s;1a!s8&!{=Id!{=:!-%U%4!-%U$S@e!z3+8!{='d!{=/d!sS%!{=2!vg-5!vg&7!vgc3!vg7!&-J44!#7SD!sJ$!w$44!w$74!w$44!w$Kf!w$:7!w$&5!w$&g!w$+9!w$'f!w$/f!sS%!w$-!#3=@9!t-&7!t-&h!#3=E7!#BaM4!-|8,S@i!tl$!#Ba=!sU%S@j!sO0!#3h6!sO&k!sO0!#3k?6!tR%l!sX0!#3n36!#3n$!sG&S@m!#3nQ;!#Ba8n!#Ba0!{V'7!{V&9!{Vc5!s@&@i!s/'l!s/'!#Q:&@k!zY06!zYKo!zY:!-0F%4!-0F$S@p!yQ+<Q!&qm,4:!uRc!,CG,!z$?7!~&F7!~&77!~&77!~&47!vOKq!}G/q!vA%!}G0!vh3;!vh&9!vh&r!vh+=Q1N!$+u$@s!}C99!}C/!tu$!vFC8!}H/t!}C2g03F^S@uQ1X!}N0!13z$@v!v#%2!}P?!sQ&w!sQ,!}P0!tr+!wa28!t_%x!}P<8!}P%!sy&S@y!}P2S@z!$>e+!w%$!vg3!zQ+;!zQc!,JQ&@t!s/'x!s/'v!s/'!+c`/48!yTK{Q?_O2O1S@|!yW$!y0&?m!yW><!yW&:!yW&}!un+>Q!yO;:!yO38!yOC9!yO,!#7i2!yG59!#D0&8!yDA!sN2!yA48!yA69!tQ/!y>49!sv0S@~!y>2!#7A$ef0O1Q@zQ@2Q!#qG'~Q@s!#q?&}!#q?2~!#q?+sO!#q?$!#q:%A!1#~'!12t$}Q1LQ4f!s2%O2dO3Q@sO3SA1Q!,cY$@s!sT$!x53!-:y%4!-:y$SA2!x5+@f0!x49<!x43:!x4C;!~]-A3O2SA4!x:C;!wj':!w=%SA5!x=;!sQ1SA6!x@5:!x@6;!x@'SA7!xC8;!s|08O3SA9!xF4012:f1Q1~f0O6!v}5=!v}&;!v}&:!v}+?!#@z;;!v~39!v~C:!|4O:!vM'9!|4A!sN2!vr49!vr6:!|4@:!sv0SA;!#@v2!/<c$A!#4q$!vi3?!vi&=!vi&<!vi+A!vi<=!vi+f0O2SA=!v9A<!ui'!/Mk%SA>!v<;!sQ1SA?!v?5;!v?6<!{j%@O2SAA!vE:<!t#0BO3SAC!z673f0Q1lQA3!vz%2SADg03GfSAE!s8$Q!|y%F!zV+!~;/!vQ<!~<-AD!yb'!}3'!|j'!|@'!{|%G!x6:A!x68!/7i%4!/7i$SA!#s`+B!tc<>!#IuN=O!#s`-4<!z,'I!xi?=!x>'<O2SAJ!wB%K!xl;!sT/O2SAL!v5&=!x?8=!sR0MO3SAN!x??@!xm&SAOQ!x:%;Q!yI%P!x:,!{eQ!vUF<!vU1;!#3P+!{l'!{K1AO!z~'!zb%Q!xt67zQAKQ7z!xt5A!xt&?!xt&R!uE+C!uE<?!uEO>!uE1=!xt'SQ4tf0!xG;>!xG'!%Bj$ATO!#OIB>!t00SAU!xq8>!s|0VO3SAW!vN2i2b1l!xv$bf0!zf&AJO2SAXg03HHQAJO1SAY!xq,!|HA!{V%AX!x&&L!u@D=!|@2!xI$!zl$Z!ty2g03IcSA[!#U;=!-MH%4!-MH$SA\!tz+!#U;<@!xNO?!xN1>O!#;?1!~;/?!xD'!sL+!xj7!sL5!vM@?!tI4!xd4?!sv0SA]!|13!#U/A!-P/7SA!$^`&1fCQ:h!x|'!|PA!{^$!v96!{W1!yB&!{\&!{2'!zn%_!u39C!u33H!u3&C!u35SA`O2SAaf0!u-$!sc%A`Q!'J0,fC!'J,$Ab!1Lw:C!'J&$Ac!'J&$Ad!sA0UO2SAeQ1YO3SAfO2!#F|%!ta%A!1Mx%!-'a-!t2'!#CQ$p+048QAbf;Q1MQ3x!$6q$Q1MQ!1Pm$!1R?'!1Q|'!1QT'2=Q!1Pc+SAg!vn$2O6Q:hQAdQAf!tY3Q!tY2S!tS/4QAcf;Q1Q!tS-QQ!s|-!ss2U!ss2Y!ss/3QAef;Q1U!ss-U!ss-!$e8$!wU$e!x;%f=f1g03J=f1QAgQ2AQ4=f0O5O2i2c2Hr!t&$c!s+$0O4SAhO4O4i2d3HmspB212d!s+:ai2e4__rc!s4$e!sh$di2f4Hinv!s4$f!%l@$n211100001012!$@e%!sF$ai2g3Hf!tQ%g!sSEh2H!1TG$h!sRC!|c&!sL&0!sL-122000i2i1e!u-$ii2j4Hsok!s4$ji2k3Hfb!s3$ki2l3Hv!s3%li2m5Hpin!v3%mi2n4Hsc!'`-$ni2o4Hsc!%,b$oi2p2H!/_B$p!~q%`Q4}O1!++?,!,tB%!'TI,!'T['!'Tm'!'U#'!'U9'!'UK'!'U]'!'Uo'!'V%'|!&8N+5~O3SAiQ61O2SAj!sH&!,o}-4<Q!,ox,Ak!$GY'3SAlO3SAmO3SAnO3SAoO3SApO3SAqO3SArO3SAsO3SAtO3SAuO3SAvO3SAwQ!,oDD6IQ6XQ6\Q!,jX-6`Q6dQ6n!+gbrAQ7BQ7CQ7D!,4k4Q1C!s%<!+t|74jO2!s7'Q!,Xu/!,3sI9!&r`&Wf9!&r$-!+u/<I!sO1O4SAx!&s#'88!sx+!s~&Tf9!+:;%9O2!+hD0SAyO!&s9F!&zHC!+eoV!'o[$;|Q9@!'wm1O6SAz!tAC!+vD\i!&u@H!sd:fQ8MO7SA{!sg[hQ8PO7SA|!sgD!&vjN!tSQ8Q!wbA9@Q!',R/A}!vO/!,S41!&wQa!,01%!s+$[i2q4__x!$xo$q!s+$!&]l0B012\!}hK7p!#_Z%1V!&]j%!+F%/SA~!,07%<!%HB%3Q1lf8f9O2SB0!,075<O2SB1f>O2SB!s=$B1f@O2SB3Q8V!t:'lf8!+l;$lf<f=O2O3Q1FfDQ1`f:f;!sw0Q7vO2Q1]Q7v!%AW2!s+S!$}]'!s+$!,0?Fq!s+$!,0E5f!'vM+41O2!,/p?7x!$&01Q!,S91A!,S;=p+03eOF!yA$!%#\pV!s+$!'x:$!,/l&!,QE&84eQ!,MW2Av!+zg+87Q8BQ!,GX~!,GX1!{%?!#9k75B!#9k'8DQ8F!#9k+!sU3QQ8dO!,k~C!#96,!#9d&3Q!#8jH!+z3E!#8j^6P!#8j4B4!tAD!+{N[iQ!,E>F!#8KD!#8+D!,Cc[8OQ!,Ar0!uXQ\!%BdAP!#8H/O7SB5!t9+8SO8SB6!#8Kz!#8Ch!+\l+Vf4!$>B$!#8C/B7Q:K!#8C-4Q!#8:-B2QB3!#7q-:!#7q$;f<!#7q%Q1`f7f;O2!,A6&!1vH%!#8&21lf9Q1l!#8C&SB8!#8:$B8!#8:~!#8:T!,@zD!#80$0O1!+~X7?!,@jC!#80v!,@j+B9O6Q8`eQ!,@62Au!,3=~!,3=3!#7T5R!+}v,LO3SB:!+074B;!#JD7!#7/&!#I}:7Sf6!#I}1B<!#I}-6!su86Q7TO4!sa/SB=!sd%>!#I~d!#I,~fQ8{O7SB?!sg[hQ7_O7SB@!sg[gQA}O7SB!'7{+8o!#5^o!,2qH!#FW$!#F:&!#Ep%8O2SBB!#F8$CQ1FQBBf;O2SBDQ1Ff=!#4b$!sK$EO2SB!0?h&8U!,3#Q!#4/N!&}w2!+<R'o!#E''!#3v/!#3m'!$M]$!,@l1?!,3I4?!v~$!#3^wQ8weQ!,@=2At!#DT,y!,Ls~!,Ls,!#3`8QQ96!'YMB!~n-!#C]+!~L%!#C]d!#Bdf!~&E!}cE!#@,-|O8SBG!}Gv!w\;8TQ!#?5$BCQ!|x$Q<AQ1`f5f8!#>1$H!#?0+6Q7uO2SBI!}$~!}$&!'RZ8!#=\G!|m/!vX%!|mzCQB9O6Q90eQ!,<j2As!,<jE92Q93Q!,;r6!|IC!,IE,8FO3SBJ!#MT:RQ8cO!-:TI<5f2!,UM$BK!#<u-!,Hs/SBL!}0C!#<1f!':5D!,9v}9B!#;m%!&2_,!#;mj!'TE7!#Ic&!%0g$!#Ic1N!,,S%7!#Ic%2Q1mf6!&C~$BO!'m6&BPO2Q1`Q8sQ1mf7!sE&Q!':^'8WQBE!#IR-8UO2SBRQ1]Q8U!#IEP!~$CGf0!,,h1!#Gl%!}a$!,9U72!,,t9!':o0!#XL$9LeQ!,862Ar!,%H+9OQ9PQ!,7#6Q!|fD!#F]+!#is5!{}$!,7&F!#U6}8lQ!,6lF!,64O!#Rn-!{A}0!{A5S!#cC%!{A'3Q!{7+O!&TE&!+&e$!{0%}QBH!{$,B!%f1%BI!z}~!z}0!zx6!{8$!z}KSBTO6Q9XeQ!,5?2Aq!zc9!z`+8G!#N43U!#N4A!#7q$V!,LH&BW!#7_~!#7_&!#6s[8j!#6s%X!#AD+!,dGb!vk2!#6I$9`!z1'!->G%BYO2SBZQ!,cfZf0Q:V!#5:K!+UB7Q9\eQ!,7L2Ap!,7L4Q!#4m=8bQ!-+a6B[!#4u2V!#4u~!#4u1!#3m-G!x;Y!x21SQ8=!+ZZ%:KQ1`f3f6!#35$!#E}&4!,MA%!#EzI!xH8f0!~TL!x?'!&Ak/Q9QQ!~K%aeQ!,6{2AoQ!,/11AnQ!,#O-AjQAm!x_0!%p'T!+}[D!+|WB!+<K$!&e|'!+|3PQ!+{Y$!+{=$:5Q=QO!+{%7Q!+zn4!+z=$!+z2'1X!$2$$!+]E2Aj!+z22Al!+z2Z:<Q:=Q!+y5:!|}3BJ!'_$\!#mb9:DO6SB!#6\C!+v}[:F!#nmACQ!+oo1B]!yV,!+v_M!xl'I!#=},^Q!+vD$!}f'!x=$Q!+v/Bf0p+!+u~<5!yL/!#DG%:MeQ!+th/!$1t+!#<L2!|^U!x#;PO6!w|D!+sZ+!sl;RO6O!'d[YB^Q:TQ:U!,JyC!#:L$Q!+r^12`Q:XO1!|l4kO4eQ!+f~>Q!+fw9AwO3O4SB_eQB_Q!+fr$!+fb'Ak!$6q2AjQ!+e;&SB`!+e95B`O4SBaeQBaQ!+]%';0Q;^Q!+LI?!#If>95!#;l3b!#;l1:Z!#Rb'7S!+#I0!yAZ!#x~E9@Q!,'Y3O6SBc!~UZ;k!,u+^8{!#3;F!,ea+B!$3[-;l!#JoeB!#]R<A~!#tw%3f1O2f6O2Q1Ff8QBY!#JY'4Q5~O2!,No$!#t~$V!-$o%Be!#JL?!#J@C!s+$H!#g7-eO2SBfQ3H!#4^%!'f0&!+O&0f5p!1HM%3!+O1'!,Y7/!z|<!z^4!#Z='!+/K097!#C^Ec!#Hr\!+ONF!#Qq<!y81o!#IS_!y2;BN!+-f&f1!$4m+!#Ig$!xl&gO2Q1_Q1]QBe!'l2B!#Io=!xt+BfQ3D!xg4!xc;FR0!+6M/!+PO/!+LA-!+HB7!+Ef,!#P;;!#J-$;y!s+$zQ8bO3!#J96!$Bz8L!,$<%f1Q8h!#5C~:C!$/C6!zY^!+EvE!+E$D!+DS,!{ET!$,nE!,:C'!tz-!+E-&!{sv!#Yv'1!#Yv4!|5&]f4!+Ea&!,hG&f9Q!|2%]f5!+E]<!|4V!+Ex8!|H2f5!+F+-!|E$!,h41!+F16<1Q!+Evx!#pF8!$%&,!$#]~!$#]N!#t:g!#jt,!+Fk'O!#~X~!#~X<!#t@$BFQBR!z>D!#=NH!#}k@42!#}k>3!$Cd$2Q!+GK1B!+GM-!{,%!#}k~!#F\=!zW&[!$SyE!/+V&7W!/,_37V!+GS,88!sQ,U!-<\R!{:F!/$mD!$Ohe!{:-!+?G&O!$=Jl!#|OB!#?x'8!#El%1Q!-W$-8}!#]O,f7O2QB!%fm$f<Q1`!-WY%Bh!#i`$7rQ!+8K/!{na!-y0/!#@T%!+H?&<9!#7;1Q!+G{/5!+G}-!#7H$!#|Y-!+H&=!#C43!#i<+!#ho~!#hoN!#hP,!+UGc!#hP:BZQ!+U3Z!wp%!wd2!#<:+!#h='5!+In%p!+EP4!#ug;!#3C,!#}~f!#}\f!#|s,!}t,!#tTq!}W%6!}W+9H!#t4/9G!#tF$!$/C$!#Po$]Q8s!}CC!#PUC!#so8!xC@p!+Jp1!#Jg6KQ;WQ!+Gl-!+C|<!}<5!#cID!#c,D!#ar-!+CKK!tY'^Q1FQ8=Q:SO2!+CJ=!#aU$!+CA54!v0/p!+CA;!+Bl0!y$3!#Ma:7RO3!$0T,!/CZ6!#<m=7S!#T\/5!#Th/!#<`'5Q7V!#<NF!#Tu[<?!#[\a!,PXF!+C}~F!#VG1f!#F$i!#=b@!#Ma&2!$SY4!$#{&!+DD%5!#]#/P!#]#'6f4!$$Z&7tQ1FQ9JQ!#=r%f6!+D;H!#3`I!s+$H!#3f$!+D>8!#3s2!#9-,!+DJ8=!#3p1!+DJ;!+=0%Q!+99%!+62&Q!+3G?Ai!+3G$BiO4SBjQ<|O2Q!+#^$!s4$Q:hQ>rQ=AQ>|Q!'zm&?=Q!'z?-Ai!'z?5B!'_B=BiO3SBk!&c5'Bk!'z?4Bj!'z?0=HQ=LQ!'ui-=TQ!'t@6=W!&m:%!'nb$Q!'jl$!&ivu!#[M3!#oB1!#B6D=!#GjC!#>&D!#Al,=nO8O8SBl!#Amj=p!#fm$f6QBgO2SBm!#fz'4O2SBn!#Wl$1lf3Q3U!#x}$!|@/SBo!#B8I!#Or'7O2SBp!#Ob%!%X8&Q!'i7/fGp+03kO8SBq!|&-!&le~!&le0=weQ=xeQ!'f~6={Q=~Q!'bI-!'`}6>7Q>9Q!'Yw$!'YQ%!'Up{!zee!'T[,!yrm>IQ!y4IQ!xT~!xT?>JeQ>KeQ!'RI6>NQ>QQ!'NP-!'M+6>]Q!'HR'!'H+%!'E9{!xTfi!xTwk!xT~!xThneQ>oeQ!'Ar6>sQ>vQ!'=f-!'<B6>|Q!'9H'!'8z+!'6/{!xWe?7!#9lo?8!#9l$r!yJk?9QA~Q!#9b$!#9Y0K!#9Y6s!#9YI!#9L6p,1S!#9G/!'KF~!'KF<??eQ?@eQ!'3e6?CQ?EQ!'1LB?GQ!'/B'!'-t+!'+%{!#3tpr!#3tn!x}HQ!xW~!xW@PeQ?QeQ!'&k:Q!'&f3!'&[-BiQ!'%t%BuO4SBveQBvQ!'%o+Q!'%jd4<Q!'%j8BwQ!'#}'Bup+03jQ!&}R;Q?^Q!&}E9!&}84!&}0'!&}$'!&|x'!&|p'!&|h=5qQ!&x_;?lQ?nQ!&k{4AiQ!&k<+!&k1-!%E8$4Q!&k%&?vO9SBxQB`Q3xQ!&fe3!s@$O4SByO!&fe%Q!&f`1!vU%!&f[-?}QBu!&fP/By!&fP$Q!&ba<Q@6Q@7Q@8QBxO1SBz!&_i7Q@:Q@;QBzO2O!&_U%B{Q!&_>3Q!&_90Bx!&$c'!&^w7Q@@!tD&|!%}c'!&^m$Q@C!s@&}!%T/'!#7H&!&^h8@EQ!u20B{Q!&[|B!tm/!&[b7!te-!&[b%!t]:!&1w5!&[H2@I!%VF&!&Wv:@K!u85!&TqA!u8/!&TW7!u8-!&TW%!u84!tL'NQBz!&Qi,B{Q!&QLB!tL/!&Q27!tL-!&Q2%!tL2!vV7!&Pp1@V!vV+!&M:3@XQBz!&KI,B{Q!&K+?@Z!u&0!&G|7!u&-!&G|%!u&4!t:+!&G_>@]!t:0!&D|7!t:-!&D|%!t:0!v<7!&Db1@`!v<+!&AZ3B{Q!&AF?@d!tp0!&>W7!tp-!&>W%!tp2!&>W/@f!sx0!&;O7!sx-!&;O%!sx-!uh7!&;51@m!uh+!&7W;@o!tV0!&5L4@q!tV/!&2^%!tV0!s`%!&-[-@sQ@y!sF&SB~!&/->!&,,1l!s~4!&+k1@~!sF&!wt%!&%n$B~QA0Q!&$^7!&$D1A9!se+!%}56!%|s2A;!t\'!%yv4!%pu2AC!t%/3f0QADQ!%va=AG!t&2!%uj,!%l-2AN!t&4OQ!%rQ=AQ!t&-!%px1!%g42AW!t&/bf0QAXQ!%mb=AZ!t&'!%lT4!%l:2A]!sR+!%hhGA_!sV+af0Q!%ar$pB!%ak>!s+$!%ac%!s+$f!%`ZGg!sLH!%aNc!tl$i!s+$j!s+$!%aM$l!s+$m!s+$n!s+$oi2r3Hn!%`s$rf0O1n10212:12001021112i1112@!sU$!#uO$0!&pw@a!#D;%!3c88!s@$p+03^p+03!3cAHp+03!3cDAei2s3A1!,pq$si2t3P2'!s3$ti2u3Z4!v2%ui2v3Z!#K,%vi2w3Z3!-jD$wi2x3C!sg&xi2y3C!s@&yi2z3C!sg&zi2{4Wlb!%dm${i2|3HK!%>g$|i2}2U!#JP$}i2~4UPB!%e-$~i304UST8pB2130i314UST!sB$31i323US!s3%2i333US!sN%3i343MO!wu$34i351T!s1$5i363MZ!s>%6!s9'73_H9pB0137i383HGR!s3$8i393_H8!s3$9!yH7!yn/i3:3_H7!sS$:!sSE;3_H6!sS$;!sSE<3_H5!sS$<!sSC!sF+0!ss;=3_H4!ss$=!sSE>3_H3!sS$>!sSE?3_H!yl$3?!sSE@3_H1!sS$@!uwEA3_H!s3$3A!sSEB2_H!sR$B!sR?2!sR$C3Hf!~9$3Ci3D3HIN!s`$Di3E4HOUT!s4$E!uDEF5Hstrm!sU$F!tqEG3HPB!sS$G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2R!~]$3Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2Cw!s2$Pi3Q3Hol!s}$Qi3R3Hao!s3$R!weES4Eout!sT$S!sTET3Ein!sS$T!ubEU2Lh!sR$U!sREV2L!v5%V!sREW2Lw!sR$W!{+EX2HC!sR$X!s+$>i3Y2MF!s2$Y!t8C!sL$?!sLH!}_FZ3HR!tY%Z!sSC!wNC!sl$A!sLHB!xBE[2Zs!sR$[!sxHN!v/HO!sLHP!x/C!v{%i3\2MP!s2$\!w/E]2M!}E%]!tRH!#65E^3Hpb!sS$^!syHB!syE_3Har!sS$_!sSE`3Hsc!sS$`!sS'1!{X<a4El!05K$3ai3b3Eh!s3%b!xxEc3Ew!sS%c!sS=i3d3HS!#;@$di3e3HRZ!s3$e!t/Ef2H!#8&$!#FV+0!u>;g4Hto!#4G$gi3h4Hpo!#;[$hi3i4Hpo!s|$3ii3j3Hav!s3$ji3k3Hpd!s3$ki3l4Hle!#4^$li3m3Q1!#@A$mi3n2P!#=#$ni3o2P!#@s$o!u9Ep2P!sj%p!w~Eq3HDI!sS$qi3r3!tY'ri3s1!#4>$si3t2M!u@%ti3u2m!uZ%ui3v4reg!wT%vo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fp_e : forall regs (regs0 : bvmap 5 word) m1 m X (r : word),
  DI m1 m X -> FPS m regs0 -> FPREGS regs -> getr regs0 1 = r -> ret_ok r ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_flush_pending + 0xc0)) : word) m s6u_rom) (mkst R r m s6u_rom)
    /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 18]%bv = false -> getr R r' = getr regs r').
Proof using HFR0 HK48 HL.
  intros regs regs0 m1 m X r HDI (C1 & C8 & C9 & C18) (P8 & P9 & P2) P1 Hret. open_di HDI.
  rewrite P1 in C1.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18.
  assert (P2' : getr regs 2 = zw (SP + -32)) by (rewrite P2; f_equal; lia).
  run_gen_open FPINS 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
    [bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fp_pre (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Theorem call_fp : forall regs m1 m X (r : word),
  DI m1 m X -> getr regs 10 = zw strm -> getr regs 2 = zw SP -> getr regs 1 = r -> ret_ok r -> fp_pre X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_flush_pending) : word) m s6u_rom) (mkst R r M s6u_rom)
    /\ DI m1 M (flush_pending X)
    /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ (forall r' : reg, reg_in r' FP_CLOB6u = false -> getr R r' = getr regs r').
Proof using HFR0 HK48 HL HWF MEMCPY TFBITS.
  intros regs m1 m X r HDI P10 P2 P1 Hret (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  (* [comment removed for export] *)
  destruct (fp_a regs m1 m X HDI P10 P2) as (R1 & M1 & Hms1 & HDI1 & HFPS1 & FR1 & A10 & A1 & Hfr1).
  (* [comment removed for export] *)
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 M1 X ((waddr! (AddrU.f_flush_pending + 0x30)) : word) HDI1
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  assert (HFPS2 : FPS M2 regs).
  { apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
    eapply (FPS_agree (Fbits S p ds) M1 M2 regs HFPS1 Hag2); [| lia | lia].
    unfold Fbits, ds6_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  set (X1 := tr_flush_bits X) in *.
  assert (FR2 : FPREGS R2).
  { destruct FR1 as (F8 & F9 & F2). unfold FPREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
  (* [comment removed for export] *)
  pose proof (fp_len_equ X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  destruct (fp_c R2 m1 M2 X1 HDI2 FR2 ltac:(lia) ltac:(lia) ltac:(lia)) as (R3 & Hms3 & FR3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* [comment removed for export] *)
    destruct (fp_e R3 regs m1 M2 X1 r HDI2 HFPS2 FR3 P1 Hret) as (R4 & Hms4 & B2 & B1 & B8 & B9 & B18 & Hfr4).
    exists R4, M2. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HDI2|]. split; [exact B2|]. split; [exact B1|].
    unfold FP_CLOB6u. reg_frame.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B18 & B1).
    pose proof (fp_len_equ X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* [comment removed for export] *)
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrU.f_flush_pending + 0x60)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & C10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HFPS3 : FPS M3 regs).
    { subst M3. pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & _). destruct HC as (_ & _ & _ & _ & Eout & Hao & Hol).
      apartF 0%nat 7%nat A07. apply FPS_write_other; rewrite ?fbytes_length; [exact HFPS2 | lia | lia | lia | lia]. }
    assert (FR4 : FPREGS R4).
    { unfold FPREGS. rewrite !Hfr4 by reflexivity. exact FR3. }
    (* [comment removed for export] *)
    destruct (fp_d R4 M3 M3 X1 (Z.of_nat n) HDI3 FR4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact B18)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & FR5 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    assert (HFPS5 : FPS (fp_tower M3 X1 (Z.of_nat n)) regs).
    { apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06. unfold fp_tower. cbv zeta.
      destruct (ds_pending X1 - Z.of_nat n =? 0);
        repeat (apply FPS_write_other; rewrite ?length_Z_to_le_bytes; [| lia | cbn; lia | cbn; lia | lia]); exact HFPS3. }
    (* [comment removed for export] *)
    destruct (fp_e R5 regs m1 _ _ r HDI5 HFPS5 FR5 P1 Hret) as (R6 & Hms6 & D2 & D1 & D8 & D9 & D18 & Hfr6).
    exists R6, (fp_tower M3 X1 (Z.of_nat n)). split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
      eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
    split; [exact HDI5|]. split; [exact D2|]. split; [exact D1|].
    unfold FP_CLOB6u. reg_frame.
Qed.

End Walk.
End FXG.
