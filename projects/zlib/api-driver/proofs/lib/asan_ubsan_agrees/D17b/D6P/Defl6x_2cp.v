(* mmap-port (Part D, unit E, E15 W4,           ): the P twin of COMMENT_STATE in        's              (W2) on the dsl
   PLAIN image (D6P), generated from my D6P/Defl6x_2np (NAME_STATE) by                 , as        's                
   makes COMMENT from NAME on U: the code is NAME's moved by +0x174 (the end by +0x160: no gzindex := 0), the comment
   pointer at gzhead + 56, status := HCRC_STATE at the end.
   - the inlined flush_pending: [cfa_blk] +0xbc0, [cfc_blk] +0xbcc, [cfd_blk] +0xbfc, [cm_flushp] all of it;
   - [cm_entryp] +0xb2c, [cm_headp] +0xb84, [cm_crcretp] +0xbb4, [cm_fretp] +0xb40, [cm_copyp] +0xb54, [cm_endp]
     +0xc4c, [cm_end2p] +0xc74, [cm_loopp];
   - [comment_blkp] COMMENT_STATE whole: from +0xb2c to HCRC's body +0xc88 or the early return +0xdf8, against        's
     gzx_comment, with a0 = strm at both ends (                D6P/Defl6x_2hp starts at +0xc88 with a0 = strm).
   The model and the pc-free lemmas are Defl6x_2np's (imported). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6x_2np.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_2cp () := KReplay.lz_vm "#%96C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z!tRn8GzHeader9gz_h!s0$!uz>4list00C!tL[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!w125Logic2eq00C8!xQ[PropExec4getrK!{YD!|n>1Z!|g/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!}-x:ds_pending!t/y9ds_gzhead!zQkx_1p9gzx_cells!s|tapartC!#3gs;gzh_commentK!#6cB1!{~83and00C56Stdlib6ZArith6BinInt1Z2le!{1@1!yX}gzindex!ti<6of_nat!wro7nul_len!tB<3add!sC=mul!v,y>ds_lit_bufsize!wt>t!tl=pow!vj=modulo!#3_^6MemRel4cell!wZa2DP5DPImg5psegs!{?<3nat!#6J3!sE21!}'u8gzh_tex!w1>opp!tF{ime!t%u6gzh_os!t#u=gzh_extra!|e$!v2yhcrc!~dpgzx_buf!t}u9!v,+!yR<4land!uDtstr!wCzname!#BO9x00I!#BOZ6CatSim6msteps!#C@gmks!#8{e6Segs6p7s6p_romC<!swc:!wp&2cp3FXG4Walk:cm_copy_pc!#9Gx8put_byte!t,y;set!#=V'!t0k9!t0&Gz7buf_get!#Mj<bool00!#:m^9!#GN$Tac6reg_inK!#O#@2!sFB1K!t{A2C4!~p&5Lists4List2In!uZ=prod00K!sFA1!#3Qn:gzx_r!#GH$!#>hd<disj_frange!#H@o;!tu$egionsC!#Fr7not!v6tcell_m!u>t!s}$!#[9-!#6a-or02I!s@;0!s@85False!yN4!s],1!s@9eq!#J_9!#Qm$0I!z}'9micromega:ZM!s1';!#;+$!v/$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!}4=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#4^>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!#5zA1!sxA=!sx0C!y]<4find!y^F8!vHI5!#T$C2!soI!xNF7!#4~76eq_i!#Ddf!#?r'np;gz_str!#>c`!t#+<DeflSlow6_1p6wf_lb!#8Ao>!#Y['_hullC;!t%_2DP2Zd4DS6p9ds6p_SIZE!#;7^8DSLayout6p_strm!sr`Z!sr&8zsl!thm=p!#`@&!#Lh_!#;c:!wa$!{F7!#8r:!|AE5Psatz06!sOK2!tLN1!#:@?3!sD@1!#3`E5!u'K!sOL7!tDF!#3fE5!yc_7BitsLib2BR!yWj!#o4$Fd!supRZ!#Lcx9ds_windo!#jty7ds_prev!t+}!#jo_!t+Dstrm!w@~_siz!#R,y<ds_hash!t1%!|0f6BR_out!#7`g;dsl_scalars!swh:dsl_array!#aGl9TreeM!s0$tree_len!t{i9dsl_pendA!#QHe9!s7$!w`c!ss&6mapped!u\h8d!#>&e!tf&5!#Tnc!te,p!#5Gr6ZIface7arr!#gWo!s~/get!#CSjprev!srkhead!#DGg;z!~oj!sw'9zsl_input!#J#iBlkApi6p8zsl_outA!#=vn6RZmisc!syo3CST!uqr5rod!$/wk!ts%GDo!#t@<sub!|[s3arr!#<^x8cs!z-&!#S`;length!tMy:cs_out_!#BJ{<cs_avai!{c$!xro<!#c|$_fact!~Zi6zp!#@8c!sr'5zp_in!ufo9dsh_flush!s|o8!#=P$_i!#\15;ZifyClasses;rew_iff!y?$!#Z61Peano2lt!siB5mkrel!#bD;3nat!$0k44Znat5Nat2Z6inj_l!|6=3fs!sC-!#mp$7ListDef3nth!#5+q3ZRF!tZ=snd!$:;@;bv_unsigne!#{IkApip4dp_S!swo7dp!#L=`!sz65d!|+n!sx+za!#>Aip_zalloc!totf!toh8zp_zfre!#c2e!$D<'9frame_img!#HEe:fields_nth!#Ndll!s1$!#K%lvals!#y~69nth_error!#e0k<ds6!#bR'!s|l@!s|/!#cPm!#8f$!#h/$ij!w7_:FillWinMem5!$C\`!#7%8:zr!#{B'!#D<:8eqb_spec!#9o;7reflect!$C`=3eqbK!#9Q96Forall02I!|G_!$&`$8sidecond!$'V`!st+c_deno!|C`!$+J+3mkE!#;7<app!t5i6NoVa!#Tc`!ss,2F!$/?i3F0'K!xOo5!st_!$QO,4e!#{R$!tjo3!stf6!}O%01!u^p3!u^p1K!$b#?5Instr;branch_!sX&!uDo1!#<Ze<cell_read_at!#{x78!#{x$_r!#55;9mod_small!#phE6!$?Ed3rdnC!vgi2ed!$g4:?!s<26BvBase=bytes_le_to_Z!v2<7add_0_r!#8EB1!#7Oe9scs!#7Pn=!tj%_of_rev!$4R73and!u2a!t=,7pins_okI!|&o0!#wgD4!yZkvv!v#i8vb_go!#:[k8f!sup7rg!su$I!#8'l!#@4f7flat_ok!sqf6sok_ok!~oK>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#Y'8e!#XAEe!#YOA7!#Z:%!sMB9and_morph!#8u8!#Z|$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[zDapp!v@>9is_nonneg!#7p;>pow_po!sND:pow!sJ'!td59SatDivModCZ_mod!sP&!s{C6to_na!#7~i8!}x&!~oj;!z`&ound!$TJx7dfCx2cp!#C<e9sym!$z:%1!#4pfsentry00K!srm!tfg!u]-!#6[f3run!yCj!uZ$!ti%!$~Z=N00!#c~@5bv_eq!#9-fregs!#9-j_reg!#<Ujchang!$%C`!st-sr_pi!$+o`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Ggd!vF+_log!#LT[7CatExec6wbytes!#KdRZ_to_le_!sc$!$V]9x!$]Alw_4p;DI_!$cjc!s~2x_1p=DI_s!$cbd!#h{5HREGS_via!|si:!$c<$_sub!#R_E7".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ===== COMMENT_STATE's model (       's D6U/Defl6x_2 text, over Defl6x_2np's str_loopm) ===== *)

Definition gzx_comment (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_comment h with
  | None => (set_status X HCRC_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (hcrc_update h s1 beg1) HCRC_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_comment_eq : forall h X, ds_status X = COMMENT_STATE ->
  deflate_comment_state h X = let '(st, b) := gzx_comment h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_comment_state, gzx_comment. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_comment h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the walk kit (Defl6x_1p's) ===== *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(* the stops of the COMMENT runs: the loop's joins, the returns from its calls, COMMENT's body, the early return and the
   callees *)
Definition dfCx2cp : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xae8)); (addr! (AddrP.f_deflate + 0xafc)); (addr! (AddrP.f_deflate + 0xb2c));
       (addr! (AddrP.f_deflate + 0xb5c)); (addr! (AddrP.f_deflate + 0xb68)); (addr! (AddrP.f_deflate + 0xb74));
       (addr! (AddrP.f_deflate + 0xb9c)); (addr! (AddrP.f_deflate + 0xbec)); (addr! (AddrP.f_deflate + 0xc14));
       (addr! (AddrP.f_deflate + 0xc28)); (addr! (AddrP.f_deflate + 0xd98));
       AddrP.f_crc32; AddrP.f_crc32_z; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_flush_pending] [].

Local Ltac runn pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx2cp fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_scratch6p := (Defl6x_1p.DI_scratch6p ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_regions := (Defl6x_1p.gzx_regions S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Abbreviation SI := (Defl6x_2np.SI ds).
Local Abbreviation SI_copy := (Defl6x_2np.SI_copy ds).
Local Abbreviation SI_adler := (Defl6x_2np.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2np.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2np.SI_s ds).
Local Abbreviation fp_pre6 := (Defl6x_2np.fp_pre6 ds).
Local Abbreviation fp_pre_HI := (Defl6x_2np.fp_pre_HI ds).
Local Abbreviation call_crc_pbop := (Defl6x_2np.call_crc_pbop ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gz_str_byte := (Defl6x_2np.gz_str_byte ROM mem S p zp ds sp).


Local Abbreviation NM_CLOB := Defl6x_2np.NM_CLOB.

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite Defl6x_1p.land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].
Local Ltac gx2scd := first [ reflexivity | lia | dsred; lia | dsred; reflexivity | gx2sc ].

(* ===== the inlined flush_pending (+0xbc0 .. +0xc48) ===== *)

(** +0xbc0: s2 := strm->state, _tr_flush_bits(s2) (ra := +0xbcc) *)
Lemma cfa_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb68)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 18 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xb74)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) Z56.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
    (@nil bool) [RVal (EVar 32)] NoBounds (@nil Z).
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.

(** +0xbcc (s2 = state): a0 := strm, len := MIN(pending, avail_out) in s5; len = 0 -> +0xb40; else
    memcpy(next_out, pending_out, len) (ra := +0xbfc, s3 := len zero-extended) *)
Lemma cfc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 18 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb74)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0xae8)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 18 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xb9c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  (*                   , zlib 1.4 (plain listing deflate+0x57c ..): the shape of Defl6x_2np.nfc_blk at 1.4 (`bltu s3,a1` on
     pending < avail_out, avail_out by lwu, the length in s3 / a2 only) *)
  intros regs m1 m X HDI HRG P18 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  Local Ltac cfc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      cfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      cfc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      cfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      cfc_fin R Hms HRG HR Hfr.
Qed.

(** +0xb9c (back from memcpy; s2 = state, s3 = len): next_out / avail_out / total_out / pending_out / pending,
    pending_out := pending_buf when pending is left 0, a0 := strm, +0xae8 (1.4 read order as Defl6x_2np.nfd_blk) *)
Lemma cfd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 18 = zw S -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb9c)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xae8)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac cfd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. cfd_fin R Hms HRG HR Hfr.
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. cfd_fin R Hms HRG HR Hfr.
Qed.

(** the inlined flush_pending from +0xbc0 to +0xb40, against the model's flush_pending (Defl6_4p.call_fpn's proof) *)
Lemma cm_flushp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> fp_pre6 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb68)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xae8)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG P10 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (cfa_blk regs m1 m X HDI HRG P10) as (R1 & Hms1 & HRG1 & A10 & A18 & A1 & Hfr1).
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 m X ((waddr! (AddrP.f_deflate + 0xb74)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
  assert (B18 : getr R2 18 = zw S) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (cfc_blk R2 m1 M2 X1 HDI2 HRG2 B18 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C18 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - apply Z.eqb_eq in Efl.
    exists R3, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|]. split; [exact (Hz3 Efl)|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B19 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_deflate + 0xb9c)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (cfd_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact C18)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & E10 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact E10|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== HCRC_STATE's blocks ===== *)

(** the record's comment pointer cell (at 56) in DI's current memory *)
Local Ltac gz_ptr_cell GC GA HDI m1 m X CP which :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _);
  pose proof GA as (AG & _);
  lazymatch which with
  | 40 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  | 56 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  end;
  apply (gzx_cell_m m1 m X) in CP; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ which 8); [exact GA | rcin | lia] | lia | cbn; lia].

(** the record's hcrc cell in DI's current memory, with its unsigned value named *)
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

(** +0xb2c: no comment -> status := HCRC_STATE, +0xc88; else a2 := pending (beg), the loop head +0xb84 *)
Definition cm_entry_pc (h : gz_header) : word :=
  match gzh_comment h with None => ((waddr! (AddrP.f_deflate + 0xc28)) : word) | Some _ => ((waddr! (AddrP.f_deflate + 0xb2c)) : word) end.

Lemma cm_entryp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xad4)) : word) m s6p_rom) (mkst R (cm_entry_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (gzh_comment h = None -> DI m1 M (set_status X HCRC_STATE))
    /\ (gzh_comment h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 56.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & SN).
  pose proof (Defl6x_1p.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40.
  unfold cm_entry_pc. destruct (gzh_comment h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; C; ds_pending X].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace C with 0 in * by lia.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.

(** +0xb84, the loop head (a2 = beg, a0 = strm): pending <> pending_buf_size -> the byte copy at +0xb54 (a1 = gzhead,
    a3 = pending); else HCRC_UPDATE(beg)'s crc32 call (ra := +0xbb4) or straight to the inlined flush at +0xbc0 *)
Definition cm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
     else ((waddr! (AddrP.f_deflate + 0xb68)) : word))
  else ((waddr! (AddrP.f_deflate + 0xafc)) : word).

Lemma cm_headp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom) (mkst R (cm_head_pc h Y beg) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y ->
        getr R 11 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y) /\ getr R 10 = zw strm)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrP.f_deflate + 0xb5c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold cm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
      [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0xbb4 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, the inlined flush at +0xbc0 *)
Lemma cm_crcretp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb5c)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xb68)) : word) M s6p_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0xb40 (after the flush): pending output left -> +0xdf8; else the byte copy at +0xb54 with a1 := gzhead,
    a2 := 0 (beg), a3 := 0 *)
Lemma cm_fretp : forall regs m1 m Y G,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xae8)) : word) m s6p_rom)
                       (mkst R (pend_pc Y ((waddr! (AddrP.f_deflate + 0xafc)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ (ds_pending Y = 0 -> getr R 11 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

(** +0xb54, the byte copy (a1 = gzhead, a2 = beg, a3 = pending): gzindex++, put_byte(comment[gzindex]); a NUL ends the
    loop at +0xc4c, else back to the head +0xb84 *)
Definition cm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrP.f_deflate + 0xbec)) : word)
  else ((waddr! (AddrP.f_deflate + 0xb2c)) : word).

Lemma cm_copyp : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 11 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xafc)) : word) m s6p_rom) (mkst R (cm_copy_pc l Y) M s6p_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [11; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_2cp ()) [] "#?DGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003ng005TS1DQ!s%-g0062g007PS1EQ1DO1g0080S1Fp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg009?S1Gg00:TS1Hf9f8f7O<g00;jS1I!s],5flush!s[$f;O5g00=;S1J!u<%=US1Kf<g00>\S1LQ!vF$??S1MQ11Q!vY%NO1S1Og00?]S1Pg00@9S1QQ15Q1OO2dO3O2g00@\S1Rf7O1O3Q!t+$Q1Kf=Q!sz$Q1M!w-'1!w1+SO1S1TO1S1UQ1PQ!sx&U!sx&Q1Rf9!ss1>!ss-1Q!sf%VO1S1W!sf-W!sf,g00AfS1Xf;O1!sp+Dg00CGf<O1f:O3g00DgS1Yf?f;f:!vb&6g00F=S1Z!wA:f<!sS'O:!sz$?Q!x-&O1S1[g00GSS1\f9!x?$I1S1]!sG'f8O2!tD$ISS1^g00InS1_g00JJS1`g00JhS1af@O1O2Q1_Q!s2%g00LIS1bg00LiS1c!v7$1O2!sJ&`Q1XfA!sY&g00N=S1dQ1XfBO1!vK$3O1!wi$NZS1eg00O7S1f!uF$!sG&!{\$gO2S1hO2Q1^!s}%fBO2S1ig00P\S1jfBg00Q8S1k!x='!x7&l!wX'!s%+!s?&mO1S1nO1S1oO1S1pO2S1qO2O2f6Q1YfFfBfAf@f?f>O6!tD$jQ1`fC!tQ,dfC!yQ-!s%%!zQ$rO1S1sO1S1t!t9%uO2Q1kQ!tZ&!}h$vO2S1w!ss&!xh&QUS1x!s{&!}j$yO2Q1`O3Q!wT$R5S1zg00S=S1{fGfCg00TJS1|Q!s%'g00TiS1}!tD%~O1S20O1S21Q1xg00UHS22f?O1!t[-:O1S23O2S24O2O5!t]$^!wp%VcQ1qO1S25Q!s]%O2Q1j!s2&Q!vJ%!sS$zQ1{fG!v/&!u&$!ta,Q21O1S26O1S27O1S28O1S29g00W@S2:!s}$!tD,Q1`Q!s;&!t:%!s2$Q1w!t:9MQ!w,$2;O2Q!u['X[S2<!s\$!uH-!s\32Q!~:$2=O1S2>O2Q29fB!tV,iQ1jfB!tE;23!t=$g00Z4S2?!u97?!u9-?!t[,!u99tO1S2@!tS%A!sp1fAO2S2AQ1jfA!t]&S2B!uI;!s%%mO1S2C!xq$2DO1S2E!t%%@!t%2@O2S2FQ1jf@!w#?!#5o'8!~5$!s}$G!w6-[TS2H!w63!t2$25Q!s@%!v#&H!yN1g00\oS2Ig00^CS2Jf?O1!}|$__S2K!vV'!}s3!s%8oO1S2L!tn'!s$/S2MO1S2NO2fGO4!tD%`=S2Og00aQS2P!tD$AfGO3Q2OQ1\!s6$@fGO3O2!s$Gg00blS2QQ1>Q1>Q2QQ1C!s%$^g00cFS2RQ1{g00dOS2Sp,2fxfKQ1LQ1<!w|11!s/11!sA-o!u?%T!uJ,U!u[3VQ1PO3S2WfIg00eVS2XO5Q!t?'1g00fgS2YfAfHO2f0Q2XO5O3!wn$!#=eFQ1GQ1HfJf0g00hHS2Zg00igS2[fHQ1dQ1afH!#7t-!v5$kIS2\fA!sC&!vL$<!t@$!#><91O5S2]!sH$!#<B&1!#<B&U!uV&^O2S2_Q1RfG!#;z$6Q15O1S2`Q1Jg00ldS2ag00mDS2b!t|$nQS2cQ2`!sp'O!sp&dQ!s=0W!s=&e!s=1MQ2CO1!sB$!s?31n!s?;9O1S2f!sB$g00o1S2gQ2`O1O3!s$'S2h!vA$oQS2iO3S2j!uj,3f1O2S2kQ1KfMf1O2O3!#C6$i201rpB1120!z;'i211MpB0121O2i221R!s3$2!xR$!#:N$E!#:N-FQ!#:%$!#9n-Q1xfFQ!#9a-!~b&JfF!~C%Q22fB!~>:!s@$!#8f'B!#8f5J!tG&yO2Q29Q2:!sX$!#8A3!sm,!s2$!#4@3!sm&!#89+Q2<!td3!sO0!#7|%E!#5L1!v-$jfE!#6L'l!sa5!#8-$Q2?!ty7?!ty-?!tP,!ty6!#7y%D!tP2DO2S2mQ1jfD!tS+n!sd5!#7\%C!sd2C!u6%C!sa+o!sa5!#7E'Q2H!x$<H!u>-H!x$22IQ2JfBO1fEQ!#71$!sl$NO2fJO4!sH$OQ2P!sH$DfJ!#6:'BO1fCfJ!#6:J!uL'dfG!zW:G!zW7KfG!zW,C!zW<C!zW-C!zW6K!tG&!zW,C!zW7!sm,!s2$!zW4!sm&!zW1C!zW6!sO'!zW&F!xG2F!xG%F!t/<!zT,!tv6?!tv-?!tM,!sm6@!{~0!{e/!sH'E!zv0!zZ/!sH'!yw0!wH;H!ta-H!wH2!yw%CO1fF!yw&C!yw'K!yw/CO1fEfK!yw+C!z/$K!ywIQ!#=+6Q2RQ1{!#;a'OQ2WfMQ!#;u0Q2YfEfL!#;p]Nf0Q2ZQ2[fL!#;f%L!#;f0Q2\fE!s>&!t|$<!tj$!#;E,!#;,$KO1O3Q2`Q!#8q'!#8h$Q!#8h-!#8c0!#8^&!#8Y-!|s$I!|s:J!|s7NfJ!|s,F!|s<F!|s-F!|s6NQ1d!t/'!|s%F!|s7!sm,!s2$!{j4!sm&!|s1F!|s6!sO'!|s&I!|s2I!|s%I!#6<'p!sa5!|v,!ty6?!ty-?!tP,!ty6!|v&H!tP2H!tP%H!tP+q!sa5!}7&G!sa2G!sa%G!v<<!}M0!wz;H!u8-H!wz2!}M%FO1fI!}M&F!}M'N!}M/FO1fHfN!}M+FO1fGfN!}MJ1!z:-K!z:7OfK!z:,G!z:<G!z:-G!z:6OQ1d!t/'!z:%G!z:7!sm,!s2$!v|4!sm&!z:1G!z:6!sO'!z:&J!x,2J!x,%J!t/<!z7,!tv6?!tv-?!tM,!sm6@!{a0!{H/!sH'E!zY0!z@/!sH'!y`0!wH;H!ta-H!wH2!y`%GO1fJ!y`&G!y`'O!y`/GO1fIfO!y`+G!yp$O!y`G!#8,FSQ2WfQ!#8,5IfP!#8,]R!#8,'P!#8,%P!#8,4I!s>&!t|$!#8,9O!#8,9U!#8,P!|\'M!|\7RfN!|\,J!|\<J!|\-J!|\6RQ1dfN!|\/J!|\7!sm,!s2$!{S4!sm&!|\1J!|\6!sO'!|\&M!|\2M!|\%M!t/<!|\,!tv6?!tv-?!tM,!sm6!|\&L!tM2L!tM%L!tM<!|r&K!s^2K!s^%K!s^<!}00!wt;H!u5-H!wt2!}0%JO1fM!}0&J!}0'R!}0/JO1fLfR!}0+JO1fKfR!}0GfBQ!#hM<OfNfMfLfKO:!u$$!#mb$101S2rg010HS2s!s<%O2S2tg010hS2u!s9%f1f0O4g011HS2vO3S2wg012_S2xg013o!tC:O5S2yQ1dfSf2O2f1!#S9+31w!|M$3i241o!s1$!#[L$15GS2z!|I%fO!|A$O1Q2xQ2yfP!vW&M!vW&!su'!uF$!#jI$!s_$[Q2P!sK$!#ja,0O2S2{O3!sq+1dQ1bQ1cf1O1!#3'-S2|!tu,51l!tj$5!t-21\!tS%!sw,OQ!s^,!sY%O!#5bIXQ2WfV!#5b5NfU!#5b]W!#5b'U!#5b%U!#5b4N!s>&!yV$!#5b9T!#5b9Z!#5bPDQ1DQ2w!vM%Q1dfU!y&1!x}%!xx+Q!xs+R!xs1S!xs&P!xsGP!wk1S!wk4!xF5!sY2R!xF8fHQ1YfXfTfSfRfQfP!#nI-U!#3F%_!u\$!#IS9U!#8a6YfU!#8a+Q!#8a;Q!#8a,Q!#8a5Y!tG&!#8a+Q!#8a6!sm,!s2$!#5Q3!sm&!#8a0Q!#8a5!sO'!#8a%T!#6Z1T!#6Z$T!t/<!#8a+!tv6?!tv-?!tM,!sm6!#8a%S!tM2S!tM%S!tM<!#8a%R!s^2R!s^%R!s^<!#8a/!wt;H!u5-H!wt2!#8a$QO1fT!{;&Q!#8a&Y!#8a-QO1fSfY!#8a'QO1fRfY!#ZmK!#43E]Q2Wf[!#435SfZ!#43]\!#43'Z!#43%Z!#434S!s>&!t|$!#439Y!#439_!#43P!}V$WO!}V-X!}V:X!}V7\fX!}V,T!}V<T!}V-T!}V6\!tG&!}V,T!}V7!sm,!s2$!zF4!sm&!}V1T!}V6!sO'!}V&W!{O2!v-$jfW!#RY'}!sa5!}Y,!ty6?!ty-?!tP,!ty6!}Y&V!tP2V!tP%V!tP+~!sa5!}\&U!sa2U!sa%U!v<<!}\0!wz;H!u8-H!wz2!}\%TO1fW!}\&T!}\'\!}\/TO1fVf\!}\+TO1fUf\!#eKTY!zQ:Y!zQ7]fY!zQ,U!zQ<U!zQ-U!zQ6]!tG&!zQ,U!zQ7!sm,!s2$!w;4!sm&!zQ1U!zQ6!sO'!zQ&X!xD2X!xD%X!t/<!zN,!tv6?!tv-?!tM,!sm6@!{x0!{_/!sH'E!zp0!zW/!sH'!yw0!wH;H!ta-H!wH2!yw%UO1fX!yw&U!yw']!yw/UO1fWf]!yw+U!z/$]!#eKlaQ2Wf_!#8S5Wf^!#8S]`!#8S'^!#8S%^!#8S4W!s>&!t|$!#8S9]!#8S9c!#eKU[!|s:\!|s7`f\!|s,X!|s<X!|s-X!|s6`Q1d!t/'!|s%X!|s7!sm,!s2$!{j4!sm&!|s1X!|s6!sO'!|s&[!|s2[!|s%[!#6t&30!sa5!|v,!ty6?!ty-?!tP,!ty6!|v&Z!tP2Z!tP%Z!tP+1!sa5!}7&Y!sa2Y!sa%Y!v<<!}M0!wz;H!u8-H!wz2!}M%XO1f[!}M&X!}M'`!}M/XO1fZf`!}M+XO1fYf`!#eKU]!z:7af]!z:,Y!z:<Y!z:-Y!z:6aQ1d!t/'!z:%Y!z:7!sm,!s2$!v|4!sm&!z:1Y!z:6!sO'!z:&\!x,2\!x,%\!t/<!z7,!tv6?!tv-?!tM,!sm6@!{a0!{H/!sH'E!zY0!z@/!sH'!y`0!wH;H!ta-H!wH2!y`%YO1f\!y`&Y!y`'a!y`/YO1f[fa!y`+Y!yp$a!#eKjeQ2Wfc!#8,5[fb!#8,]d!#8,'b!#8,%b!#8,4[!s>&!t|$!#8,9a!#8,9g!#eKX_!|\7df`!|\,\!|\<\!|\-\!|\6dQ1df`!|\/\!|\7!sm,!s2$!{S4!sm&!|\1\!|\6!sO'!|\&_!|\2_!|\%_!#6F'!t26!|_,!ty6?!ty-?!tP,!sm6!|_&^!tP2^!tP%^!tP+3!sa5!|x&]!sa2]!sa%]!v<<!}60!wz;H!u8-H!wz2!}6%\O1f_!}6&\!}6'd!}6/\O1f^fd!}6+\O1f]fd!}6H!u++efa!yx,]!yx<]!yx-]!yx6eQ1dfa!yx/]!yx7!sm,!s2$!vb4!sm&!yx1]!yx6!sO'!yx&`!wk2`!wk%`!t/<!yu,!tv6?!tv-?!tM,!sm6@!{G03!sH6E!z?0!y~/!sH'!yF0!wH;H!ta-H!wH2!yF%]O1f`!yF&]!yF'e!yF/]O1f_fe!yF+]!yV$e!yFE!#7TFiQ2Wfg!#7T5_ff!#7T]h!#7T'f!#7T%f!#7T4_!s>&!t|$!#7T9e!#7T9k!#7TP!x$$gfc!|B,_!|B<`!|B-`!|B6hQ1dfd!|B/`!|B7!sm,!s2$!{94!sm&!|B1`!|B6!sO'!|B&c!|B2c!|B%c!#5j'4!sa5!|E,!ty6?!ty-?!tP,!ty6!|E&b!tP2b!tP%b!tP+!u36!|^&a!sa2a!sa%a!v<<!|t0`!|t<!u8,H!wz2!|t%`O1fc!|t&`!|t'h!|t/`O1fbfh!|t+`O1fafh!|tF!tY02fa!yU-a!yU6iQ1dfe!yU/a!yU7!sm,!s2$!v?4!sm&!yU1a!yU6!sO'!yU&d!wH2d!wH%d!t/<!yR,!tv6?!tv-?!tM,!sm6@!z|0!zc/!sH'E!yt03!u96!x{0a!x{<!ta,H!wH2!x{%aO1fd!x{&a!x{'i!x{/aO1fcfi!x{+a!y3$i!x{C!#6oFmQ2Wfk!#6o5cfj!#6o]l!#6o'j!#6o%j!#6o4c!s>&!t|$!#6o9i!#6o9o!#6oP!{w-c!{w-c!{w6lQ1dfh!{w/d!{w7d!{w-d!{w6!sm&!{w1d!{w6!sO'!{w&g!{w2g!{w%g!#4|'6!sa5!{z,!ty6?!ty-?!tP,!ty6!{z&f!tP2f!tP%f!tP+7!sa5!|;&e!sa2e!sa%e!v<<!|Q0d!|Q<!u8,!sL%!|Q3dO1fg!|Q&d!|Q'l!|Q/dO1fffl!|Q+dO1fefl!|QD!u$+mQ1dfi!y,/e!y,7e!y,-e!y,6!sm&!y,1e!y,6!sO'!y,&h!vx2h!vx%h!t/<!y&,!tv6?!tv-?!tM,!sm6@!zT0!z;/!sH'E!yL0!y3/!sH'!xS0e!xS<!ta,!sL%!xS3eO1fh!xS&e!xS'm!xS/eO1fgfm!xS+e!xc$m!xSA!#5|FqQ2Wfo!#5|5gfn!#5|]p!#5|'n!#5|%n!#5|4g!s>&!t|$!#5|9m!#5|9s!#EmUoQ1dfk!{O/g!{O7h!{O-h!{O6pQ1dfl!{O2h!{O6!sO'!{O&k!{O2k!{O%k!#4+'8!sa5!{R,h!{R7!ty,?!tP,!ty6!{R&j!tP2j!tP%j!tP+9!sa5!{k&i!sa2i!sa%i!v<<!|%0h!|%<!u8,!sL%!|%3hO1fk!|%&h!|%'p!|%/hO1fjfp!|%+hO1fifp!|%B!vg0:fi!xb-i!xb6qQ1dfm!xb2i!xb6!sO'!xb&l!vU2l!vU%l!t/<!x_,i!x_7!tv,?!tM,!sm6@!z10!yp/!sH'E!y%0!xh/!sH'!x00i!x0<!ta,!sL%!x03iO1fl!x0&i!x0'q!x0/iO1fkfq!x0+i!x@$q!x0?!#51FuQ2Wfs!#515kfr!#51]t!#51'r!#51%r!#514k!s>&!t|$!#519q!#519w!#D/U!{+%k!{+-k!{+6tQ1dfp!{+2l!{+6!sO'!{+&o!{+2o!{+%o!#3>':!sa5!{/,l!{/7l!{/-l!{/6!sm'!{/&n!tP2n!tP%n!tP+;!sa5!{H&m!sa2m!sa%m!v<<!{^0l!{^<!u8,!sL%!{^3lO1fo!{^&l!{^'t!{^/lO1fnft!{^+lO1fmft!{^@!t|+uQ1dfq!x:2m!x:6!sO'!x:&p!v,2p!v,%p!v,4!s^'!x7,m!x77m!x7-m!x76!sm'@!ya0!yH/!sH'E!xY0!x@/!sH'!w`0m!w`<!ta,!sL%!w`3mO1fp!w`&m!w`'u!w`/mO1fofu!w`+m!wp$u!w`=!#4>FyQ2Wfw!#4>5ofv!#4>]x!#4>'v!#4>%v!#4>4o!s>&!t|$!#4>9u!#4>9{!#BIUwQ1dfs!z\2o!z\6xQ1dft!z\+s!z\2s!z\%s!~F+<!sa5!z_,p!z_7p!z_-p!z_6!sm'!z_&r!tP2r!tP%r!tP+=!sa5!zx&q!sa2q!sa%q!|i4!s^'!{60p!{6<!u8,!sL%!{63pO1fs!{6&p!{6'x!{6/pO1frfx!{6+pO1fqfx!{6>!tz+yQ1dfu!wg+t!uZ2t!uZ%t!uZ4!s^'!wd,q!wd7q!wd-q!wd6!sm'@!y60!xu/!sH'E!x-0!wm/!sH'!w50q!w5<!ta,!sL%!w53qO1ft!w5&q!w5'y!w5/qO1fsfy!w5+q!wE$y!w5;!#3CF}Q2Wf{!#3C5sfz!#3C]|!#3C'z!#3C%z!#3C4s!s>&!t|$!#3C9y!#3C8p+01@!#3FU{Q1dfw!z4+v!z42w!z4%w!}K+>!x\,|Q1dfx!z7/t!z77t!z7-t!z76!sm'@!tP9v!tP%v!tP+?!sa5!zP&u!sa2u!sa%u!|A4!s^'!zf0t!zf<!u8,!sL%!zf3tO1fw!zf&t!zf'|!zf/tO1fvf|!zf+tO1fuf|!zf<!u</x!u<%x!u<4}Q1dfy!wF/u!wF7u!wF-u!wF6!sm'!wF&w!~5&>!sH5E!wh0!wO/!sH'!vo0u!vo<!ta,!sL%!vo3uO1fx!vo&u!vo'}!vo/uO1fwf}!vo+u!w#$}!vo9!~UFp+01BQ2W!|U$!~[6wf~!~[]p+01A!~^+~!~^&~!~^5w!s>&!u,$!~^:}!~^=D!#L>Wfz!yw%z!|p+@!xG+!u0$Q1df|!y}/x!y}7x!y}-x!y}5!sp/!z$&z!y^&!t=9!z'&y!~22y!t{%y!{t3!sa/!zD0x!zD<!u$,!sL%!zD3xO1f{!zD&x!zD&!t5$!zG/xO1fz!s<%!zJ'xO1fy!s9&O!zM7!u&/BQ1df}!v|/y!v|7y!v|-y!v|9!sp'!v|&{!vW2{!vW%{!vW7!sa'E!w_?!sK'!v|0y!v|<!u$,!sL%!v|3yO1f|!v|&y!v|-B!v|/yO1f!tK%!v|+y!w7'B!v|7!~IJF!~I&D!~I6!t>$C!~LaE!~L'!sr$!~O%!s}%!~R4{!sA,!u9$!~U9!ug%!~X<H!#>8T!uu%1dp!#5H$!z>,{!z>7|!z>-|!z>9E!ss&A!zA+~!zA2~!zA%~!#3o'A!sg;!zG&}!sg2}!sg%}!{&7!sd-!z`0|!z`<!uJ,!sL%!z`3|O1!v;&K!um+!zc&E!zc/|O1f~!s<%!zc'|O1f}!s9&O!zc5!v{2}!v{-}!v{9F!uT&B!v{'!th$!v=1!s9%2Q1j!u,%!vC6!sm-E!wj0!wQ2!sN-!vk0}!vk<!u:,!sL%!vk3}!vk%A!vk&}!vk-F!vk/!sN&@!s?%!vn'}!w%'F!vn5!~QJJ!~Q&H!~Q5!t?+G!~TaI!~T/G!~T,G!~T4!t@$!sD,O!~WAF!~W=L!#cIY?!tP$!z6,!s5&!z97I!xz&E!z9/C!z95C!z9+!%Mb'3B!sp;E!sp+B!sp5B!sp+B!{'7!sm-!z[/p+01A!z^;!sC&!za'!sR'!zd2!s=&p!#8h$K!v6&A!zj-I!zj-!sT-C!sB%!zm&!s?-B!s?&O!~a7!uG'J!uG&F!w$/D!v65D!v6+D!v67!sm-E!wo3!wP2!sQ-!va3B!va?B!va1B!va9B!ur%E!va,B!va-J!va2!sT&D!sB%!va-B!vz-!%Ra3!~TJN!~T&L!~T9!tC$K!~TaM!~T/K!~T,K!~T8D!sD,O!~TAJ!~T=P!#>,XL!xd&H!y~/F!y~5G!y~+!%GA&S3C!yV0M!sp&I!z%/!sp6F!sp+F!zp7!sm-!zE3E!zE?E!zE1E!zE9E!yV%H!zE,E!zE-M!zE2!sT&G!sB%!zE-!s?&F!s?&O!}~5!ug-H!ug+H!ug7N!ug&J!vV/!%K]%!w%2!sQ-!v:3F!v:?F!v:1F!v:9F!uK%I!v:,F!v:-N!v:2!sT&!sw$N!v:/F!vS-!%Kt1!}WJR!}W&P!}W9!tA$O!}WaQ!}W/O!}W,O!}W8H!sD,O!}WAN!}W=T!#=,Wp!~T$!yW'!%LF&S3D!y/0Q!y/&M!yZ/!%M2%!sQ=!yZ3I!yZ?I!yZ1I!yZ9I!xk%L!yZ,I!yZ-Q!yZ2!sT&!v=$Q!yZ/!s?&J!s?&O!|l3!uC'R!uC&N!un/K!#3z4K!v`+K!}97!sm-!v23J!v2?J!v21J!v29J!uC%M!v2,J!v2-R!v22!sT&L!sB%!v2-J!vK-!%Dp/!|dJV!|d&T!|d9!t?$S!|daU!|d/S!|d,S!|d8L!sD,O!|dAR!|d=X!#;=XT!x`&P!yO/M!yO5N!yO+N!yO7U!sm&Q!yO5M!yO?M!yO1M!yO9M!x`%P!yO,M!yO-U!yO2!sT&O!sB%!yO-!s?&N!s?&!yO,g015`!xOFp+01V!sd$p!vY-R!vY$S3E!v\&!tG$Lg0177!sn>!x>$Qp+01P!s[+NQ2EQ1yQ3Ep+01Eg018OS3FQ1JQ2tQ!%K}&Q1`Q1gO4!s7,!s\$O4S3GO3g018iS3H!s[4y!sJ$Q3GO3S3IQ!sH52;!s}%!sH%J!sH7>!sj/K!sH73!sj/L!sH7@!sj/M!sH,3G!s:&N!s\7G!s~,g019CS3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2Q3FQ3IQ3U!s/$JQ3T!s/$KQ3S!s/$LQ3R!s/$MQ3Qg019`Q3NQ3Pg01::S3V!tc%O2!%|8+O3O3Q2r!t|&2vO3eQ1!sV$TS3W!tv$gg01;0S3XO1Q1EQ3XO1g01;\S3YQ!#hR$S3Zg01<:S3[!&@7%1<XS3\g01=<S3]!s;'=gS3^g01>FS3_Q3_g01>fS3`g01?FS3a!%RH$@1S3b!s1&TS3c!vN$3O2S3dg01A7S3e!y8%O2O3S3fg01AZS3gQ3fO4g01BAS3hO7g01BaQ!tK&Q3`O2S3ig01CCf0f2Q3VQ2ag01D5S3jO2S3k!wg$!s9$Uf0f2O2Q3jO!tB$EA!tR$`f1O3O4S3li264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129!sr$!$v;$df0!|x&mQ3mO3pB1129f0!}B$O1i2:7__arith!so$:i2;;liafast_de!t;%;O@Q1PQ!ws'Q!wn/Q3ZQ!wZ,E`S3n!v0,^Q!wK$Q3`Q3\!s=9aQ1DQ!w5%1!v_$og01FDS3pQ3dO4Q3hO7S3qg01FkS3rQ3_O1!ssBog01GMS3s!wu$!sh$O8Q3iQ3l!vl%!v`%!vW%!vO%S3t!tP$jQ1`f0O2S3u!#7l$Q1df1!v_&vO2!#8w,9S3w!ve&f}O2!v\%!vM%!vKGQ!vFXb!s+$d!vO'uO2O3Q3sg01H4S3x!vj-lO2S3yQ1<O3S3z!vg+{Q!vbI!t7%f!st'yO2S3|!t:$Q!st+!vsC!s`$_!zA%!%6`'S3}!s;%Q3v!$}l%w!vv1!vs'y!vs3!s\%EQ1bQ29O1S3~!sd&ef1OB!#<E-!#9L+O5p!#Q'$Yp+01Wp+01S!#9?6!%Tc,!|$%2!#=_&d!s6$!%8q8!sA&!%$&3p+01X!sC%!#=k%2!t9$!#=k9!sC'!#=k%!sR+!#=k+!s|,!t_,!$R%'!sd'!#?e/!s>-!s|%!s5'!#?o6!s|,!$7\/!u&6!sX6>!#A8'S!#A84S!#A8'S!tGB!#mE'!uE:?!uE1?!tk0!s|<!#W<+R!tk5R!tk+R!tkB!#Cl+Q!sm5Q!sm+Q!smB!#Cl2P!#Cl>P!#Cl0P!#Cl8P!#B}$S!#Cl+P!#Cl,X!#Cl1!sT&!{d$X!#Cl-!s?&Q!s?&!#Cl+!s$?!#JYI\!#JY%Z!#JY8!t[$Y!#JY`[!#JY-Y!#JY+Y!#JY7R!sD,!u?$!#JY<X!#JY<^!%VmTp+01VO!#3`0W!#3`<W!#3`9!u[$W!#3`/S!#3`>S!#3`0S!#3`8[!t_,!#3`/S!#3`9S!#3`0S!#3`8!s|,!#3`3S!#3`8!sX-!#3`+V!}+5V!}++!%V&'40!sp;!#3c/S!#3c9S!#3c0S!#3c8!s|-!#3c+U!tn5U!tn+!%W7&S41!sp;!#3f+T!sp5T!sp+T!w%B!#3f2S!#3f>S!#3f0S!#3f8S!~w%V!#3f+S!#3f,[!#3f1!sT&U!sB%!#3f,!s?&T!s?&O2!s$G!u|'!uU$X!|7=X!|7:!tH$X!|70T!|7?T!|71T!|79\!t_,!|70T!|7:T!|71T!|79!s|,!|74T!|79!sX-!|7,W!yU5W!yU+W!tGB!|40T!|4:T!|41T!|49!s|-@!}|3!}]2!sQ-E!|_3!|@2!sQ-!{Q3T!{Q?T!{Q1T!{Q9T!zb%W!{Q,T!{Q-\!{Q2!sT&V!sB%!{Q-T!{j-!%a%I!#<7I`!#<7%^!#<78!tY$]!#<7`_!#<7-]!#<7+]!#<77V!sD,!u?$!#<7<\!#<7<b!%ZQTp+01Z!~n=[!~n:_!sC%!~n/W!~n?W!~n1W!~n9!t_'[!~n2W!~n:W!~n1W!~n9!s|,!~n4W!~n9!sX-!~n,Z!~n5Z!~n+!%Yc'4!tJ<!~q0W!~q:W!~q1W!~q9!s|-!~q,Y!tn5Y!tn+!%Zp&S43!sp;!#38+X!sp5X!sp+X!w%B!#3T2W!#3T>W!#3T0W!#3T8W!~e%Z!#3T+W!#3T,_!#3T1!sT&!}~$_!#3T-!s?&X!s?&O2!s$E!t~$!{u-\!{u:!vB$\!{u0X!{u?X!{u1X!{u9`!vt&\!{u2X!{u:X!{u1X!{u9!s|,!{u4X!{u9!sX-!{u,[!y;5[!y;+[!tGB!{r0X!{r:X!{r1X!{r9!s|-@!}b34!sQ<E!|E3!{~2!sQ-!{73X!{7?X!{71X!{79X!zH%[!{7,X!{7-`!{72!sT&Z!sB%!{7-X!{P-!%dHG!#;cId!#;c%b!#;c8!tW$a!#;c`c!#;c-a!#;c+a!#;c7Z!sD,!u?$!#;c<`!#;c<f!%^/Wp+01^!~T:cp+01_!~T0[!~T?[!~T1[!~T9c!z9&_!~T2[!~T:[!~T1[!~T9!s|,!~T4[!~T9!sX-!~T,^!~T5^!~T+!%]>'44!sp;!~W0[!~W:[!~W1[!~W9!s|-!~W,]!tn5]!tn+!%^K&S4!u`<!~v,\!sp5\!sp+\!w%B!#3:2[!#3:>[!#3:0[!#3:8[!~K%^!#3:+[!#3:,c!#3:1!sT&]!sB%!#3:,!s?&\!s?&O2!s$C!uY0!uV$`!{X0\!{X?\!{X1\!{X9d!vW&`!{X2\!{X:\!{X1\!{X9!s|,!{X4\!{X9!sX-!{X,_!xv5_!xv+_!tGB!{U0\!{U:\!{U1\!{U9!s|-@!}E3!|~2!sQ-E!|$34!ui<!zr3\!zr?\!zr1\!zr9\!z'%_!zr,\!zr-d!zr2!sT&^!sB%!zr-\!{3-!%g^E!#;+Ih!#;+%f!#;+8!tU$e!#;+`g!#;+-e!#;++e!#;+7^!sD,!u?$!#;+<d!#;+<j!$0UXfp!#>-$!~7-^!~7?_!~71_!~79g!yt&c!~72_!~7:_!~71_!~79!s|,!~74_!~79!sX-!~7,b!~75b!~7+!%`k'46!sp;!~:0_!~::_!~:1_!~:9!s|-!~:,a!tn5a!tn+!%ax&S47!sp;!~Y,`!sp5`!sp+`!w%B!~u3_!~u?_!~u1_!~u9_!~-%b!~u,_!~u-g!~u2!sT&!|%$g!~u/!s?&`!s?&O!~s@!uW&!{+1`!{+1`!{+9h!v'&d!{+2`!{+:`!{+1`!{+9!s|,!{+4`!{+9!sX-!{+,c!xJ5c!xJ+c!tGB!{%0`!{%:`!{%1`!{%9!s|-@!|q3!|R2!sQ-E!{T3!{52!sQ-!zF3`!zF?`!zF1`!zF9`!yW%c!zF,`!zF-h!zF2!sT&b!sB%!zF-`!z_-!%j_C!#:;Il!#:;%j!#:;8!tS$i!#:;`k!#:;-i!#:;+i!#:;7b!sD,!u?$!#:;<h!#:;<n!%e'Z!tP$!}c1b!}c9k!yH&g!}c2c!}c:c!}c1c!}c9!s|,!}c4c!}c9!sX-!}c,f!}c5f!}c+!%d-'48!sp;!}f0c!}f:c!}f1c!}f9!s|-!}f,e!tn5e!tn+!%e;&S49!sp;!~,,d!sp5d!sp+d!w%B!~I3c!~I?c!~I1c!~I9c!}Z%f!~I,c!~I-k!~I2!sT&e!sB%!~I-!s?&d!s?&O!~IA!uU/l!uU&h!zV2d!zV:d!zV1d!zV9!s|,!zV4d!zV9!sX-!zV,g!wt5g!wt+g!tGB!zS0d!zS:d!zS1d!zS9!s|-@!|C3!{|2!sQ-E!z~3!z_2!sQ-!yp3d!yp?d!yp1d!yp9d!y%%g!yp,d!yp-l!yp2!sT&f!sB%!yp-d!z1-!%mLA!#99H20!#99%n!#998!tQ$m!#99`o!#99-m!#99+m!#997f!sD,!u?$!#99<l!#99;22!#LNXn!xr&j!}52f!}5:g!}51g!}59o!s|&k!}55g!}59!sX-!}5,j!}55j!}5+!%g='4:!sp;!}80g!}8:g!}81g!}89!s|-!}8,i!tn5i!tn+!%hJ&S4;!sp;!}W,h!sp5h!sp+h!w%B!}s3g!}s?g!}s1g!}s9g!}+%j!}s,g!}s-o!}s2!sT&i!sB%!}s-!s?&h!s?&O!}s?1!z&4h!z&1h!z&820!v#&l!z&5h!z&8!sX/!z&,k!wH5k!wH+k!tGB!z#0h!z#:h!z#1h!z#8!s|/@!{o3!{P1!sQ/E!zR3!z31!sQ/!yD3h!yD?h!yD1h!yD9h!xU%k!yD,h!yD,20!yD2!sT&j!sB%!yD-h!y],20!yD?!#87I4!#87$22!#878!tO$1!#87_23!#87,21!#87'21!#877j!sD,!u?$!#87;20!#87<6!%kFZ!y_%!|a0j!|a93!yD&o!|a5k!|a9!sX-!|a,n!|a5n!|a+!%j:'4<!sp;!|d0k!|d:k!|d1k!|d9!s|-!|d,m!tn5m!tn+!%kG&S4=!sp;!}',l!sp5l!sp+l!w%B!}G3k!}G?k!}G1k!}G9k!|X%n!}G,k!}G-3!}G2!sT&m!sB%!}G-!s?&l!s?&O!}G=!uQ/4!uQ%20!yT5l!yT9!sX-!yT,o!vr5o!vr+o!vr7!sm-!yQ0l!yQ:l!yQ1l!yQ9!s|-@!{A3!zz2!sQ-E!y|3!y]2!sQ-!xn3l!xn?l!xn1l!xn9l!x#%o!xn,l!xn-4!xn2!sT&n!sB%!xn-l!y/-4!xn=!#75I8!#75%6!#758!tM$5!#75`7!#75-5!#75+5!#757n!sD,!u?$!#75<4!#75<:!#HFW26!xn&2!|35n!|397!sX&3!|3-22!|3422!|3'22!#4q'>!sp;!|60o!|6:o!|61o!|69!s|-!|6+21!tn51!tn+!#9r&S4?!sp;!|U+20!sp50!sp+0!~m7!sm-!|q3o!|q?o!|q1o!|q9o!|&$22!|q,o!|q-7!|q2!sT&!s'$7!|q/!s?&0!s?&O!|q;!uO/8!uO&4!xx/3!v>53!v>+3!v>7!sm-!xu/20!xu9!s>$!xu,20!xu9!s|-@!ze3!zF2!sQ-E!yH3!y%2!sQ-!x:2!tV,!x:6!u&-!sR+!x:520!wK%3!x:+!s{%!x:&8!x:1!sT'!sB&!x:,!s?'1!s?&!x8:!#6'H<!#6'%:!#6'7!tK%9!#6'`;!#6'-9!#6'+9!#6'622!sD,!u?$!#6'<8!#6'<>!#6'X:!xl&6!{W/5!{W56!{W+6!#3a'!%_u/2;!sp&7!{Z23!{Z:3!{Z13!{Z9!s|-@!tn?5!tn+5!tn+A!sp;!{y,4!sp54!sp+4!~97!sm-!|=33!|=?3!|=13!|=93!{N%6!|=,3!|=-;!|=2!sT&5!sB%!|=-!s?&4!s?&O!|=9!uo27!uo+7!uo7<!uo&8!xN24!xN:4!xN14!xN9!s|-!xN,6!#4W%@!sQ;E!xy3!xZ2!sQ-!wk34!wk?4!wk14!wk94!v|%7!wk,4!wk-<!wk2!sT&6!sB%!wk-4!x+-<!wk9!#5$I@!#5$%>!#5$8!tI$=!#5$`?!#5$-=!#5$+=!#5$76!sD,!u?$!#5$<<!#5$<B!%F2Z29!{0+9!~k+!%Vn/2?!y7&;!{327!{3:7!{317!{39!s|-!{3,9!z`&!tO<!{3,8!#4<48!uA+8!}K7!sm-!{O37!{O?7!{O17!{O97!z`%:!{O,7!{O-?!{O2!sT&!u@$?!{O/!s?&8!s?&O!{O7!uK/@!uK&<!wc28!wc:8!wc18!wc9!s|-!wc,:!w85:!w8+:!w87!sm-E!xRB!sQ-!wc38!wc?8!wc18!wc98!vt%;!wc,8!wc-@!wc2!sT&:!sB%!wc-8!w|-@!wc7!#42ID!#42%B!#428!tG$A!#42`C!#42-A!#42+A!#427:!sD,!u?$!#42<@!#42<F!#B4XB!xh&>!{$2:!{$:;!{$1;!{$9C!s|&?!{$/=!{$5=!{$+=!#5U'C!sp;!{',<!sp5<!sp+<!{r7!sm-!{G3;!{G?;!{G1;!{G9;!zX%>!{G,;!{G-C!{G2!sT&=!sB%!{G-!s?&<!s?&O!{G5!wV5<!wV1<!wV9!%zL%2@!wV/>!vd5>!vd+>!vd7!sm-E!xE3!w~2!sQ-!w73<!w7?<!w71<!w79<!vH%?!w7,<!w7-D!w72!sT&>!sB%!w7-<!wP-D!w75!#3VIH!#3V%F!#3V8!tE$E!#3V`G!#3V-E!#3V+E!#3V7>!sD,O!#3V@D!#3V<J!%uu]2>!zT1>!zT9G!y:&C!zT/A!zT5A!zT+!+V7'4D!sp;!zW,!%}z4!t5$!sp%!%}z6!sm/!zs3?!zs??!zs1?!zs9?!z+%B!zs,?!zs-G!zs2!sT&A!sB%!zs-!s?&@!s?&O!#3&6!uG'H!uG&D!w$/!%y,42!%y,'2!%y,6!sm/E!wo3!wP2!sQ-!va3@!va?@!va1@!va9@!ur%C!va,@!va-H!va2!sT&B!sB%!va-@!vz-H!va3!~TJL!~T&J!~T9!tC$I!~TaK!~T/I!~T,I!~T8B!sD,O!~TAH!~T=N!#?+X!%{[%2!%|u-2!%|u4!yT$!y~%!+Qk'4E!yV0K!sp&G!z%/!sp6!%}g'2!%}g6!sm/!zE3C!zE?C!zE1C!zE9C!yV%F!zE,C!zE-K!zE2!sT&E!sB%!zE-!s?&D!s?&O!}~5!ug-!%x^'2!%x^62!%z?%2H!vV/!+M/%!w%2!sQ-!v:3D!v:?D!v:1D!v:9D!uK%G!v:,D!v:-L!v:2!sT&F!sB%!v:-D!vS-L!v:1!}WJP!}W&N!}W9!tA$M!}WaO!}W/M!}W,M!}W8F!sD,O!}WAL!}W=R!#Vi[!%|N'2!+I#'4F!y/0O!y/&K!yZ/!+B8%!sQ=!yZ3G!yZ?G!yZ1G!yZ9G!xk%J!yZ,G!yZ-O!yZ2!sT&I!sB%!yZ-!s?&!wq%!yZ2!uC/P!uC&L!un/I!#3z4I!v`+I!}97!sm-!v23H!v2?H!v21H!v29H!uC%K!v2,H!v2-P!v22!sT&!s`$P!v2/H!vK-P!v2/!|dJT!|d&R!|d9!t?$Q!|daS!|d/Q!|d,Q!|d8J!sD,O!|dAP!|d=V!#;=X!%{W%2!%|F-2!%|F42L!yO+L!yO7S!sm&O!yO5K!yO?K!yO1K!yO9K!x`%N!yO,K!yO-S!yO2!sT&M!sB%!yO-!s?&L!s?&O!|Y1!uc-M!uc+M!uc7!%un%2P!uc5L!uc?L!uc1L!uc9L!tt%O!uc,L!uc-T!uc2!sT&N!sB%!uc-L!u|-T!uc,!|2JX!|2&V!|29!t=$U!|2aW!|2/U!|2,U!|28N!sD,!|2BT!|2=Z!#9p[O!y$+O!y$7W!y$&S!y$5O!y$?O!y$1O!y$9O!x9%R!y$,O!y$-W!y$2!sT&Q!sB%!y$-!s?&P!s?&O!#9>6!%d/%2!%d/42!%d/>2!%d/02!%d/82!%c@$2!%d/+2!%d/,2!%d/1!sT'!xC$!%d/-!s?'Q!s?&!{?P!%cg%2!%cg8!t;%!%cg`2!%cg-2!%cg+2!%cg72R!sD,!{?B!%cg<2^!#8KXZ!x\&V!x\5R!x\?!%\}02!%\}82!%\6$2!%\}+2!%\},2!%\}1!sT'U!sB%!x\-!s?&T!s?&O!#7X1!tc+!%V702!%V782!%UH$2!%V7+2!%V7,2!%V71!sT'V!sB%!tc-T!t|-!%V7%!z?J!%Uo%2!%Uo8!t9%!%Uo`2!%Uo-2!%Uo+2!%Uo72V!sD,!z?B!%Uo<2b!$qoY!t~$V!x$1V!x$9!%Mt$2!%Nc+2!%Nc,2!%Nc1!sT'!vr$!%Nc-!s?'X!s?&!t54!%Fr$2!%Ga+2!%Ga,2!%Ga1!sT'Z!sB%!t5-X!tN-`O3!y5L!%GA%2!%GA8!t7%!%GA`2!%GA-2!%GA+2!%GA72Z!sD,!y5B!%GA<2!%GAP!wR+Z!vc%]!wR,Z!wR-b!wR2!%?`$2]!uZ$!wR/!s?&\!s?&!x_&!s]'!%8K$2^p+02!%8d-!s?']!s?+!x/H!%8D%2!%8D8!t5%!%8D`2!%8D-2!%8D+2!%8D72^!sD,!x/B!%8D<2!%8DP!vz+^!va%`!v/$!vz/_!s?-gO3p!#Az$!+cL:!tk$p+02cp+02bp+02!uI$`!+c[,!+\S-p+02h!+\VH!t%$!+\Y/p!vs$!z0+b!z0&!so'!t?$!+\_1!sN+!+\/'!sk&!+\eB!s_9d!+b3Zp+02m!z>&k!z>9!v`$j!z>al!z>/j!z>,j!z>8c!sD,!z>Bi!z>=!'jLQ!y#7j!y#Mg!y#4h!y#,e!y#Je!xF4h!xF$S4G!y&D!sb5g!y&9!u/2h!u/4i!u/,f!u/Jf!tK4i!{0I!s_+!uX1!zyK31!zy&o!zy9gp+02n!zy`30!zy/n!zy,n!zy8g!sD,!zyBm!zy<33!#69P!x<-j!x<4!$mp+2h!x<Ji!x<4l!zE&H!x?D!sb5k!zE6!tH;j!sd4m!y^I!s_+!tq2!y\I5!y\%33!y\9kp+032!y\a4!y\-32!y\+32!y\8k!sD,!y\A31!y\=7!#5WP!wU6l!wU4o!xw&I!wXDm!wX+!sR0g01HWS4!sO21[Q2Of0!t0$p+036O3!ti$4f=!+wA,!ta%2S4Kp+02cO6Q2OQ!s3%n!x5$O3g01I3!w_F!t3$!sZ$!wc$!tG'2m!w?&!$I2%lf0f!s/$mp+02d!#Ds$cO!$KS/35!#8|%o!sb,O2S4LQ1|Q1}O1!xB&m!sE1!&[V1Q4!#ax$Q4M!x~$!,UO$;O1O1S4NO1S4O!#7d&!&8{&2!$lB$Q4!#e5&!sG+!th'!$dX%30!tI&5!tI%P!th2n!sE1!&@R1Q4!&@P$Q4QQ!tS53!$b$$Q4P!tS+!}'J;!}'&9!}'831p+038!}'a:!}'/8!}',8!}'731!sD,O2S4R!}-@7!}-==!#YPW3!$`6%3!$[t%3!$I9%!wp/!x7+!sB$!wm3!&F-$Q4R!wm7!$cW$!t1&3!u`/!w~,!st/!t>%!tZ'9!v1%!&H}$Q4S!t074!t0/4!s_/!#d,&!y-I?!y-&=!y-9!}g$<!y-a>!y-/<!y-,<!y-85!sD,O!#73@;!y'=A!$8gY\!vl/;!wM%!&>0$Q4T!wM77!wM/7!u1/!#hT-!sT'8!sT/8!sT&=!sT+!wyJC!wy&A!wy99p+03@!wyaB!wy/@!wy,@!wy89!sD,!wyB?!wy=E!wyQ!vq':!vq/;!tW/!vq$g01JL!uX&3HWF!wW&_!u<'Q!,uQ'O2S4U!sq$!,uc+kQ1lQ2fO2S4VO2S4W!sw$Kb!vjC!,e='ra!#;F$,2HF!tg$!u{$p+03>p+03=p+03<p+033O@Q1^Q3H!tj$d!w=&!,i#17O1S4X!,hT'4YO2S4Zp,!&U/$!s^$,1Sg01M=O2S4!x'%!zC'!t%%4Zg01NPS4\p,1!'cV%_Q1dQ!s7'g01O\O2S4]!sd-!vM$4XO1S4^Q1hO2S4_!tz0AQ!t[%`g01PjS4a!t+3!s7&!sc&b!sZ$!xI%1000!tr2`!uI,!u;%A!sG3Q!u61!t{%!sL%!th2B!th$Q!t`1!tO%B!tO/!}2JI!}2&G!}29!xI$F!}2aH!}2/F!}2,F!}28?!sD,!}2BE!}2=K!}2P!v}/C!v}$!wv3C!wv1!sQ%D!wP&!x$6D!x$7E!yj&c!x'8E!x'0!y1,c!t/8E!t/7F!y1=FO2S4d!t/'!y2JM!y2&K!y29Cp+03J!y2aL!y2/J!y2,J!y28C!sD,!y2BI!y2=O!y2\G!x_=GO2S4e!wY5I!wY=I!x_,g01R=!#K1=!|C%bQ1cp!ys$!,D604ff!vj$Dp+03;O2!&m7+1DQ2cQ3Xg01STS4gg01T@S4h!&tK$TiS4i!sM$~O2S4jQ!s?$Q!s:&!#Dg$O2S4k!s9'}O2S4lO3S4mO3S4ng01URS4oO2!&nI&O3!&v`,V>S4p!sx$!s+$!&vl$2O2S4qf2g01V\S4rQ1DO1O4f1Q!s2+!&o'Ag01W:S4s!&oGUoQ3sQ!&w7%7O2S4t!&ny&4u!saA4t!sa$!&s:&O7!&oPIoQ3p!&pg3!x$,vO3S4w!&oXIi2<4__x!z\%<!xN&!#Cq&f!sv$xQ1_f1f!#9v%jQ!&si&!|Y-!{^-9!s+$<f!#J5&MO1!y|,FO1O1p+03<O3!&t,4p-0!yt+Q4gQ!yj'W^S4y!s1%XG!tn$gO2S4zQ4kO3Q4lO3Q!yF9!&tkE!xaW4v!w~0g01Y0S4{!sX7f3O6S4|!xIPg01YTS4}!xN1!ui$~O3!xFL=4__p!&|L$=!vx&!#C[/f0O2f1!xA,ef1!t4%50!x?6=f0Q4W!#C}+f;!x01!#o%$!#9/1fO2S51!#;>2F!#;>051!#4x-4dO2!s?-!#5l5F!#6W&!t?3G!#5#/E!#5#0O2S5!#<p3G!tX2!#6R8!sL%!sI,!tb,4e!#9>$!#;?G!'C'%3!'C'83Hp+03!'C'`3!'C'-3!'C'+3!'C'73H!sD,!#;?A!'C'<3T!#;?[I!wu0G!wu3!wr3I!xa7J!sj0H!xa53!x@8J!x@/3!y|8J!yz9K!t?0I!t?54!t?8K!t?/4!t?8K!yaN!'@$%3!'@$83Lp+03!'@$`3!'@$-3!'@$+3!'@$73L!sD,!yaB!'@$<3X!ya\M!w\0K!w\3!wY8M!wY-!sl%N!sl0L!sl5!w|6N!tl$!ux%!w#QV!w+$p+03T!vM$g01Z7S55Q1{!#R13!s+/!s%12=O!-;y-56!s5/!s9%7!su7!s/$56O1S58!sW39!tN9!sO5:g01[>!u`=O6S5;!v,1Q1h!us,O;!un%\MS5<!v[P!{d$Vg01]\S5=!ss%1g01_<S5>!s5,`ZS5?!s5,b8S5@!s5&O?!z['Dg01cVS5A!s@&Q5A!#X;&3!sJ/e6S5B!sJ+B!sJ-!&Qy$f!sB'!#X{+!$BrO3[!~4&Y!~49Qp+03X!~4aZ!~4/X!~4,X!~48Q!sD,!~4BW!~4=]!~4P!{f%57Q59Q5:Q!yU:X!tB%;Q1^Q!yPRZ!w$%!yK%XO1Q!yF%!s0$?!s0+@!um'!y<,Q!y7%X!y7:Q!y2%X!y2>X!y28!u9U!x'$Z!u9&Y!u9+Y!u9+Y!u9+Y!u97Y!u9AY!u9>Y!u95!{CJ_!{C&]!{C9Up+03\!{Ca^!{C/\!{C,\!{C8U!sD,!{CB[!{C=a!{CQ!xVQ]!u>%!xV%[!xV+[!xV+[!xV+[!xV7\!xVA\!xV>\!xV6!t+2]!t+A]!t+>]!t+3!yZJc!yZ&a!yZ9!s'$`!yZab!yZ/`!yZ,`!yZ8Y!sD,!yZB_!yZ=e!#lAP!wI-_!wIA`!wI>`!wI4!sc2a!sc>a!sc1!x+Jg!x+&e!x+9!{T$d!x+af!x+/d!x+,d!x+8]!sD,!x+Bc!x+=i!x+WB!s{&!w$<d!w$1g01fY!#;_F!sc$ef=!#E$&gdS5C!s_/!sK%!vf'+03eO8!sQ%i5S5D!#~5%!sH%!sD$4!sD%jES5E!s8%1!s8%kbS5F!sV-p!sV0m1S5G!tt,+03f!x@$g01n>S5H!t4+g01oHS5I!x^%!s?&!#op/3!w6$!$8^$B!sv%f0O1Q3rQ1AO1S5JO3O1S5K!sK,+03hf1O1Q!sB%!wc%i2>1x!wh$>!wh'O!#<q+!vD4g!vD/f!vD$Q!v?+g!v?'f!$N;$!v:%f!v:$Q!v5+g!se,!sL%!v01g!uj/!sx$Q!u~1g!u~5!u\2i!u\4!uW5!}UJ!&Lx%3!&Lx83b!t=$!}Ua!&Lx-3!&Lx+3!&Lx73b!sD,!}UB!&Lx<3!&LxP!xt5i!xt/h!xt2j!xt'i!xt/i!xt2j!se'i!xt8j!x`/j!xt6j!xtDl!xtG!u//k!u/'j!u//j!u/2k!u/'j!u/8k!ts/k!u/6k!u/Dm!u/D!z{I4!&Bb%3!&Bb8!#5m$!&Bb`3!&Bb-3!&Bb+3!&Bb73f!sD,!z{B!&Bb<4!&BbP!xL+m!xL'l!xL/m!xL2n!xL'm!xL8n!x8/n!xL6n!xLC40!xLE!tl+n!tl2o!tl'n!tl8o!tX/o!tl6o!tlD1!tlB!z8J!&8c%4!&8c83j!t9$!z8`4!&8c-4!&8c+4!&8c73j!sD,!z8A4!&8c<4!&8cP!x1$40!x1142!x1&41!x1742!wu-!sR$!x1242!x1D4!x1C!t]/3!t]'2!t]83!tI/3!t]63!t]D5!t]@!yfJ!&/<%4!&/<83n!t7$!yfa!&/<-4!&/<+4!&/<73n!sD,!yfB!&/<<4!&/<P!wz+5!wz'4!wz86!wf/6!wz66!wzD8!wzA!tB57!t-/7!tB67!tBD9!tB>!y<J!%~M%4!%~M842!t5$!y<a!%~M-4!%~M+4!%~M742!sD,!y<B!%~M<4!%~MP!w_29!wK/:!w_6:!w_D<!w_?!sn+;!t&6;!t&D=!t&<!xaJ!%v-%4!%v-846!t3$!xaa!%v--4!%v-+4!%v-746!sD,!xaB!%v-<4!%v-P!w3%=!wG6>!wGD@!wG=!sl+?!slDA!sl:!x3J!%n/%4!%n/84:!t1$!x3a!%n/-4!%n/+4!%n/74:!sD,!x3B!%n/<4F!x3VA!w1DD!w1:fV!#dwQ4D!v6$!#dw$4BO!#dw%!s0%?!s0+@!s0&O?Q1^g020VS5L!#:#%Dg021_S5M!u%'!vg%!$:/&g022mS5NQ1D!t4&CO1O2g024ES5O!s=2O7!z0$!t&/5]S5P!t&'lQ1~Q!ss&>!s\+Q!sn&>!sn?6iS5Q!sn7?!sn4?!sn1g0285S5R!ss'!#{4'!vt&1S!v@&CO1O6!sW%9FS5S!sW'!sN$!sJ-!#[O$2:US5T!sG83!sG%;mS5U!x=PE!to%!sp,<g02=@S5V!sT$!w1,!vK,!ue,!s]-5!zc'O!#<gL!$K`%4!$K`84!t4$!$K``4!$K`-4!$K`+4!$K`74?!sD,!}wB!$K`<4!$K`P!z0+FQ!{w;Q!{r/E!z5/!s8,!z}2GQ!{h>F!{h4F!si9!{c=F!{c4!si/!{^'G!{^<F!{^&Q!{Y+G!{8/F!{Y&Q!{T%!sB4!#:J$!{OQH!uK&!sk+<Q!{J1F!{J+F!{J+F!{J+F!{J4!vK/H!w6?G!w64G!w66H!w6?G!w64G!w66H!w6<G!w64H!vr/G!w61!sB4!w6WI!uK&!sk+!w63G!w6+G!w6+G!w6+G!w61!#3XI!$R-%4!$R-84Cp+04!$R-`4!$R--4!$R-+4!$R-74C!sD,!#3XA!$R-<4O!#3XXJ!zS?I!zS4I!zS6K!zS?J!zS4J!zS6K!zS<J!zS4K!z7/J!zS1!sB4!zSWL!uK&!sk+!zS3J!zS+J!zS+J!zS+J!zS2!vI/L!vI?K!vI4K!vI6L!vI<K!vI4L!v,/K!vI1!sB4!vIWM!uK&!sk+!vI3K!vI+K!vI+K!vI+K!vI/!}tJQ!}t&O!}t9Gp+04N!}taP!}t/N!}t,N!}t8G!sD,!}tBM!}t=S!}tYN!yf?M!yf4M!yf6O!yf<N!yf4O!yJ/N!yf1!sB4!yfWP!t`%!sk,!yf3N!yf+N!yf+N!yf+N!yf0!u\/P!u\<O!u\4P!u@/O!u\1!sB4!u\WQ!t`%!sk,!u\3O!u\+O!u\+O!u\+O!u\,!|BJU!|B&S!|B9!z@$R!|BaT!|B/R!|B,R!|B8K!sD,!|BBQ!|B=W!|BQ!xy'R!xy<Q!xy4S!x]/R!xy1!sB4!xyW!sp%!sk-!xy3R!xy+R!xy+R!xy+R!xy-!u-/T!tj/S!u-1!sB4!u-WU!sp$!sk-!u-3S!u-+S!u-+S!u-+S!u-'!{#JY!{#&W!{#9Op+04V!{#aX!{#/V!{#,V!{#8O!sD,!{#BU!{#=[!{#Q!xK'V!x//U!xK1W!sB/V!xKZX!w1%!sk,!xK3V!xK+V!xK+V!xK+V!xK+!te+X!te/W!teZ!xY$X!sk-!te3W!te+W!te+W!te+W!te%!z0J]!z0&[!z09Sp+04Z!z0a\!z0/Z!z0,Z!z08S!sD,!z0BY!z0=!/#eP!x&%Z!x&/Y!x&Z!u9$[!sk&Z!x&6Z!x&+Z!x&+Z!x&+Z!x&&!tGU]!tL$!sm&[!tG6!$Hu'4!$Hu'4!$Hu'!sX$!%I6I4a!yI&_!yI9!sB$^!yIa`!yI/^!yI,^!yI8W!sD,!yIB]!yI=!-t[P!wdR_!u>%!w2%]!wd$1^g02>PS5!vj%O1Q1^!sz&!s6+Q5Gg02?eS5X!t1@!t#&^O1O8!v]$!si%!{#%!tO%g02A5S5Y!s\'O2S5ZQ1GO!#j?6a!#zZ@!yo1_!yo+_!yo+_!yo+_!yoNe!yo&c!yo9!x{$b!yoad!yo/b!yo,b!yo8[!sD,!yoBa!yo=!-jEM!sJ%f0Q!y'%a!y'2b!y''Q!x~Ia!x~'c!sd%!x~-bQ!xl=d!$$HB!t`,c!t`Rb!t`'d!sd%!t`-c!t`>e!#|,>!zL1c!zL+c!zL+c!zL+c!zLNi!zL&g!zL9!~1$f!zLah!zL/f!zL,f!zL8_!sD,!zLBe!zL=k!zLU!x],e!x]Re!x]'g!u-%!x]-f!x]>h!$%dB!tNKf!tN'h!tS$!tN/g!tN>!$L&<!z'2g!z'+g!z'+g!z'+g!z'N!%m'%4!%m'8!}w%!%m'`4!%m'-4!%m'+4!%m'74c!sD,!z'B!%m'<4o!#5QV!xKKh!xK'j!tT%!xK-j!xK>l!$'4Ek!sf>!$J8:!y12k!y1+k!y1+k!y1+k!y1M5!%k;%4!%k;8!|i%!%k;`5!%k;-4!%k;+4!%k;74g!sD,!y1B!%k;<53!y1W!wc$m!wc=50!wcIn!wc+n!wc+n!wc+nO1O5f0!sZ2o!sZ+o!sZ+o!sZ+!'E$+!$_-$!#zC+5!'=0%eQ1l!$dB,2S5[!wr&!sX/>!sX,!$dn8!#c~+!sM'B!sM2g02ARS5\g02BfS5]!tp%!sT$1Q!s5%!sW&1S5^!t'/1dQ1bg02DES5_Q1Dg02DeS5`!sh/O2O1S5ag02FFS5b!sA/S5cO!%k2$bQ!sf$Q!sa%!t<'O2S5dO1S5eQ!s_%!s?/!#8k%1_Q1`Q!so%_Q5eQ5a!y,'O!#Y=K56!|A%54!|A9l!z?$!|Aa5!|A-53!|A+53!|A8l!sD,!|AA52!|A=8!#KhO!zG52!yF%!z5<3!z5I3!z59Q5\Q!z'+3!z'%!yt5!y/0!sO'!yj%gQ!ye+!s<$S5hO2Q!y/2h!y/,g!y/0!uH84!uHI4!uHF4!uHK4!uH,i!uH,!s<$S5j!uH5j!uH,i!{OT:!{O&8!{O850p+057!{Oa9!{O/7!{O,7!{O750!sD,!{OB6!{O=<!{O]>!t%'!xeF7!xeF7!xeK7!xe,k!xe,!s<$S5l!xe5l!xe,k!{,>!tw$8!twF8!twK8!tw,m!tw,!s<$S5n!tw5n!tw,m!z\R>!z\&<!z\94p+05;!z\a=!z\/;!z\,;!z\84!sD,!z\B:!z\=@!z\]?!t%'!x<C;!x<K;!x<,o!x<,!%zg$5p!x<5p!x<,o!z32!tN/<!tNK<!tN,q!tN,!s<$S5r!tN5r!tN,q!ybP!-<+%5@!yb98p+05?!ybaA!yb/?!yb,?!yb88!sD,!ybB>!yb=!-<AQ!wk1>!wkK?!wk,s!wk,!s<$S5t!wk5t!wk,sO!#4F1!t/8@!t/,u!t/,!s<$S5v!t/5v!t/,u!xrN!-6U%5D!xr9<p+05!-6X`5!-6X-5!-6X+5C!xr8<!sD,!xrB!-6[<5H!#3VU!wL8B!wL'!wI,!s9&!wF3!sE'C!sE&!wR%!sx5!sF&!uj&!sf5D!sfBD!sf,!xQJ!-0U%5!-0U8!s|%!-0U`5!-0U-5!-0U+5!-0U75@!sD,!xQB!-0U<5!-0UQ!w'1F!w'BG!w'-4!#9d-=!vg$!sb%D!$5b'5J!$M2;f0!$Lz-5!$@R%i2?1z!tm$?frQ5[fEO6!st,I!$N$=[!su0!0b3$7!tr1>!t7+!tr0K!$BL1!th,!sW$!$AQ%!tc&o!#Cq+fB!tj/!$C:4!sN'!st0I!tg7?!t6+!tg0!$@#2!tg,!sW$K!tg0l!#=|+f?!tg/!$D84B!tg2!tM,O7g02Gi!{IC!&#Y2!{V&,2HH!zr%!}t&G!sD$!ye$!sN&!0sa&2LO1S5wO2S5xO2S5yO2S5z!sa-!%},%S5{!s5$dp,1S!xc$2!%U&<N!z[$!s$2S5|O2Q!t4%}O2S5~!t4'j!{`$!yg&!{Z%1d!yx,5[!s^&O2S60!ti/!xX+!s[,P!s[71!s[1Q!s[3!w]+!#ZM$!#C''2!sj-2!sj0!%Yx+S63Q1_Q4b!uQ%64O2S6!&8D1!%Y_'S66!tB&!s:'!vi&2!0~8$67O2S68!sq&9O2S6:!sq/g02IBS6;!xr$!u8-!s8+Q5fO2S6<!u,+=!sb/JNS6>!sb+S6?!&/k$Q!s;+!{n'^!uq0@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6G!#8x$5zQ6G!#8CI!%gf%5!%gf85Hp+05!%gf`5!%gf-5!%gf+5!%gf75H!sD,!#8CA!%gf<5!%gfP!vN%1^Q5~Q6F!vWJ!%d\%5!%d\85Lp+05!%d\`5!%d\-5!%d\+5!%d\75L!sD,!vWB!%d\<5!%d\P!vN%1^Q60Q6E!vWJZ!vW&X!vW9Pp+05W!vWaY!vW/W!vW,W!vW8P!sD,!vWBV!vW=\!vWP!vN%1^Q61Q6D!vWJ^!vW&\!vW9Tp+05[!vWa]!vW/[!vW,[!vW8T!sD,!vWBZ!vW=`!vWQ!vN$1^Q62Q6C!vWJb!vW&`!vW9Xp+05_!vWaa!vW/_!vW,_!vW8X!sD,!vWB^!vW=d!vWQ!vN$1^Q65Q6B!vWJf!vW&d!vW9!uB$c!vWae!vW/c!vW,c!vW8\!sD,!vWBb!vW=h!vWQ!vN$1^Q6:Q6A!vWJj!vW&h!vW9`p+05g!vWai!vW/g!vW,g!vW8`!sD,!vWBf!vW=l!vWQ!vN$1^Q6=Q6@!vWJn!vW&l!vW9dp+05k!vWam!vW/k!vW,k!vW8!sD-!vWBj!vW<60!vWQ=Q6@g02KY!#K?d!#JY$!sN%O2S6HQ1_!s6'!ud$4O1S6IO2S6J!&`B$B!%%~Q5o!w~%!#Pw$mO!#}@%!s0%?!s0+@!s0&!%gw$!#NL'o!$x{G5nO1O!$x{/!s8%!$lS05o!$m>=!si1>!si>!$c3;!si1?!si3R!si+!$ZZ9!sT$!$ZZ/5o!sI$!sE-!$S,+!sB5!{S$!$F;P60!uK&!sk+!$Jy15!$&m'5!$&m'5!$&m'!sX$!%%GU6!%L-%6!%L-85jp+06!%L-`6!%L--6!%L-+61!}}8j!sD,!}}A6!%L-<6!%L-Q!yj&61!{JH60!{J3!s8%!z_162!{J>!uT%!{J/!uf&!si4!{J<!si1?!si3R!si+!{J:!sT$!{J062!{--!sE$!{J,!sB5!{JW3!uK&!sk+!{J2!y%$!v,+!uL,!sX-!%%G;63!w6?2!w642!w663!w6?2!w642!w663!w6<2!w643!vr/2!w61!sB4!w6W4!uK&!sk+!w632!w6+2!w6+2!w6+2O!%%GU6!%Qx%6!%Qx85np+06!%Qx`6!%Qx-6!%Qx+6!%Qx75n!sD,!#3XA!%Qx<6:!#3XX5!zS?4!zS44!zS66!zS?5!zS45!zS66!zS<5!zS46!z7/5!zS1!sB4!zSW7!uK&!sk+!zS35!zS+5!zS+5!zS+5O!%%G;67!vI?6!vI46!vI67!vI<6!vI47!v,/6!vI1!sB4!vIW8!uK&!sk+!vI36!vI+6!vI+6!vI+6O!%%GS6!%VX%6!%VX862p+06!%VX`6!%VX-6!%VX+6!%VX762!sD,!}tB!%VX<6>!}tY9!yf?8!yf48!yf6:!yf<9!yf4:!yJ/9!yf1!sB4!yfW;!t`%!sk,!yf39!yf+9!yf+9!yf+9O!%%G96;!u\<:!u\4;!u@/:!u\1!sB4!u\W<!t`%!sk,!u\3:!u\+:!u\+:!u\+:O!%%GQ6!%Z9%6!%Z9866p+06!%Z9`6!%Z9-6!%Z9+6!%Z9766!sD,!|BB!%Z9<6!%Z9Q!xy'=!xy<<!xy4>!x]/=!xy1!sB4!xyW!xI$>!sk-!xy3=!xy+=!xy+=!xy+=O!%%G76?!tj/>!u-1!sB4!u-W!sc$?!sk-!u-3>!u-+>!u-+>!u-+>O!%%GO6!%],%6!%],86:p+06!%],`6!%],-6!%],+6!%],76:!sD,!{#B!%],<6!%],Q!xK'A!x//@!xK1B!sB/A!xKZC!w1%!sk,!xK3A!xK+A!xK+A!xK+AO!%%G26C!te/B!teZD!sp$!sk-!te3!%^x'6!%^x'6!%^x'!sX$!%%GK6!+Fh%6!+Fh86!t4$!+Fh`6!+Fh-6!+Fh+6!+Fh76>!sD,!z0B!+Fh<6!+FhP!x&%E!x&/D!x&ZG!vj%!sk%E!x&6E!x&+E!x&+E!x&+EO!%%GY6!tL%!sm&!%WI56!%WI'6!%WI'6!%WI'!sX$!$exI6!+A]%6!+A]86Bp+06!+A]`6!+A]-6!+A]+6!+A]76B!sD,!yIB!+A]<6!+A]P!wdRJ!u>%!w2%H!%%G%!${=$6JO!${=/!s6&!$m/K!ul$8!vS$!sd%!zu%!tE%!$gb<6L!%%'M6!%R9'6!%R9'6!%R9'6J!ySN!+=Y%6!+=Y86Fp+06!+=Y`6!+=Y-6!+=Y+6!+=Y76F!sD,!ySB!+=Y<6!+=YM!sJ%!%%'&6L!xl2M!xlRL!xl'N!sd%!xl-M!xl>O!%%'K6N!t`RM!t`'O!sd%!t`-N!t`>P!%%'K6!%OT'6!%OT'6!%OT'6N!zLN!+;A%6!+;A8!}m%!+;A`6!+;A-6!+;A+6!+;A76J!sD,!zLB!+;A<6V!zLU!x],P!x]RP!x]'!td$Q!x]/Q!x]>S!%%'i!vH$!tN$S!tS$!tN/R!tN>T!%%'I6!%N$'6!%N$'6!%N$'6R!z'N!+9:%6!+9:8!}w%!+9:`6!+9:-6!+9:+6!+9:76N!sD,!z'B!+9:<6Z!#5QV!xKKS!xK'U!tT%!xK-U!xK>W!%%'D6V!sf>X!$|FG6!%L^'6!%L^'6!%L^'6V!y1N!+7+%6!+7+8!|i%!+7+`6!+7+-6!+7++6!+7+76R!sD,!y1B!+7+<6^!y1W!t{$X!wc>[!wcI!&p^'6!&p^'6!&p^'!uN$5g02LoS6K!vfC!$+b=Q27!':Q$g02NDS6Lg02NoS6MQ27Q!,+9%!v}$SO1S6!1hn$S6Og02OGS6Pg02OlS6QQ1DQ6MQ1bQ1jg02PKS6RQ27Q6NQ3V!sC$NO2Q29Q1y!s7&!so%SO<!/0v3!'@x%!';6+!/4+D6NO2S6TQ3pQ3|!'9N%!'9L:Q6Of0!'8?$O4i2@7!/60%!s9$@O>Q5H!vh%g02PmS6U!t|$Dg02QJS6VQ2tQ27g02QfQ1G!w4%2sp!w91O6S6W!/@M0`O4S6XO4S6YO3g02S9S6Z!sF&6YO3!yA%1^Q1_!#^6'g02SVS6[Q1<f0O2S6!-Jn$Q6\Q68O2O2S6]f4f1f2!'@d$S6^O2i2A2Hx!zV$A!s+$>Q1=Q6]!zB0^!zB1!sQ$!zB$!ycb8!'H+%6LQ6MQ28!yY0mO1S6!-Q[$S6`Q6PQ!yO1Q6RQ28Q6_!yJ'_!yJ+!y?l_O2!y<J`!y<,!y14Q!y+'Q!y#&8Q6WQ!xM%aO3Q!xH,a!xH1!$UE+!x:/<!x:%bf6f1Q6^!#3\%!x+/b!x+0`!x+:g02T@!wz3HPO4!'^~%,1SO2g02UQ!sK=!$XB,g02Ve!sP86?g02X7!sl9!$[^%g02YIS6c!ug&!ud&!s5'!'d]%g02ZX!smC[jS6d!sm1d!sm4]8!zwSp,2HFO:!'68'Q!%S4'!$^b12Q1V!$^N/6eO2S6fQ6eO2!sT7!s%'4!$_53S6!,tU%_!s^1!'5k1!sp21Q1T!sp3!s$1Q6fO2O2p+06[!2I8:p+06g!%:T+=!#;'%h!2GA&y!2H2$6hO2Q1R!yC$!#\2%!sU8l!sU&i!sU$!v[,vO2S6jO1S6k!sd=4^!sd&l!sd%!z3+1S6mO3!t@9!vO%!vr$S6n!sg&o!t|&!$@>%!'+:O6k!#@E%i!#@E8a!tM$!#@E`j!#@E-h!#@E+h!#@E7a!sD,!#@EAg!#@E<m!#[PO!w1/jQ!xlBkQ!x^$!xI7kQ!x;$!x,4kQ!wj;!sg2l!t&=l!t&:l!t&9!xlJo!xl&m!xl9e!t0$!xlan!xl/l!xl,l!xl8e!sD,!xlBk!xl<71!xl\n!wG=o!wG:o!wG:!se170!se970!se7!x+I73!x+%71!x+9i!t-$!x+`72!x+-70!x++70!x+8i!sD,!x+Bo!x+=5!x+[72!w&:3!w&7g02^M!#tU$72p,1Sg02_[S6pg02`k!&yo-71!vA%1SO6S6qQ29Q1v!s+$!uc$!'^D%9Q3VQ1?Q!2,R$6QO2S6rO1g02b9S6sQ6rQ6pQ29!y3$!sQ%1DO1Q6!sV%q!sA&O<!+'8'72!$ta'vO2S6t!tB0O5g02b!xn$3!x5+!uB$+03:O5!sm,3!sm'2@O2S6u!sm$X!sR$!sm&cmp+074!sm/3p+03;!sm/4!sm+fO2S6!ux$!$sQ'5g02eG!#G_^!+,_'6!#Gg/!s=,O!#Gl'3O1Q!$T+$w!#Gi8!s['!sS'!#N-%!zn'S6xQ26Q6I!#H4&!sr$y!#H-b4vQ3p!#H4&!sy$z!#H1Cw!#H12!#J\06Q1|!/V+$6!0EE$Q6IQ4^O2S6|!#J\9!uN$6yQ6{Q4^!uW&4^!yo$!uT`6z!uT,!sv$!uQC|!#J\3@g02f\!#JO%!&ZM+gi!#PU@}Q6XO4!#K-&6Q!s7&O2g02iC!#4%%!$E/%7!+8r$6~Q1`!sG%eS7!%3J&!s<%3g02jHS71!s6&2O2Q7!+4o%6!+;j%7!$@/$1`O2Q2aQ!sh+!sK$7!%Ii%77!t:$7!-{+%!#7ZH!%DP%7!%DP4aQ1=f3!2k@9!#G;11Q2!#G59S73!#DE$74!sq?!2kg375!s]&6n010!s#$20!#Zn$!#93[!%F%-7!%F%+7!%F%774!sD,O2S77!#96>7!%F+<7!%F+N1!xF0!+<O%7!+9m%`O3S78g02jeS79g02kFS7:g02lTS7;!#5l%:g02m`S7<!xC$g02njS7=!sz$cQ1D!#6/$c!z<$j!s9'!$b#%!s=%!%&''!sC%+077!s1,8!sK&!#7U$9!sL'!tv&9!s\/4!sv'a!sv/!uP&2!sX,O2S7>Q2g!~F$!/oM0!s$'g02oGS7?O3g030TS7@g031]S7AO4S7BO3S7Cg032gS7Dg0345S7EQ1|!s%f6{O1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]!#=i%!u?;!sL%^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO4S7fQ2cQ7:Q7DQ7EQ!sN%gQ2E!t0,!sS%hO1S7iO4S7j!sX-]Q2f!sP-!sK$kO1S7lO4S7m!sP%g035Cg036QS7ng037]S7oQ7iQ7eO2S7pQ1`!|r+3S7qQ7n!t$&4YO3S7rO2S7s!tD-!sX%!#<#%!tI&!tD$tO1S7uO4S7v!tI+8kS7wQ3jg03:9S7xQ7ug03:kS7yQ1`O1O4S7zQ2gQ!}_%S7{O3S7|O3S7}O3S7~O3S80g03<9S81!|Y'Q!#@q-9O1!s0,f7g03=IS82!{d11!/s/'!s9$:O1f0O!+NY$?S83!/o0H!#^r?dQ3g!'xm+!/q=A84!t`+f0!tX%1!s>$5!'|1&7;O1O1!#;^$!s+$;S86Q1x!uJ/!%:=$eQ1yQ3~O2O2S87O2S88g03=gS8!v@/87!'|]'!s%%Q!#eF%!s%7!'|{0!+';%7LO2S8:!s:1KO2S8;!s:1HO2S8<!s:1FO2S8=Q4mO3O3S8>O3!'}V%S8?!t=:MO2S8@!s:&8=!sC06{O2S8A!s:029O2S8B!s:18O2S8CQ4lO3S8D!tK%E!tK-F!tK3!t7+!sp+8C!sy16O2S8G!sy$!s$%!sq&H!sq&!uG<IO2S8I!uG92!x#$J!v?$S8K!s}-L!s}'!s/a!uW,!x02JO2S8M!s:1GO2S8N!tx:1O2S8O!s:10O2S8P!xM+Q!v92R!t\'!vB+!w>'!sA,R!sA4H!u1<8<Q!x40S!sY'S!sY4!yW+IQ!z40T!sY'!s/P!t74!uH5!t|6=Q!z9%!tI&U!sP3!w<&NO2S8V!sd4!wN+!zF'!wC+8P!{?&WO3S8X!w;2Y!th'!s/b!v,a!xOG!sA,!{8G!uNe!+2P&!s$~!s$F!#Mt+!+:9,!s+&!#N-$f3!+:I%8O2S8ZO4S8[f9!s:&5O2S8\!+:N$!+:z36O2S8]f4!s5&9O2S8^O4f2!sL07O2S8_f9!+;7+S8`O4O4S8a!+;AC3>JS8b!+;AU!+9y$!#Et$!{Y$c!#P;%5|O2S8dO3S8e!+;e,VO2S8!0-_&!t&G8fQ!+5^%!sg%SO2S8gQ4~O3S8hO3S8iQ3sQ8c!+<1'S8j!+6i+!0--V!+<K$!t=%TO2S8k!+=e&8l!t$f!ty+S8m!suC!+::9!+9`9;O6S8n!vtHk!#WX&!yM$oO3S8p!wm$!00]$yQ10Q!,Wa$S8q!t~+rO7S8s!u'q<O6S8t!u'A!xR&!tW,uO7S8v!tWq=O6S8w!tWBe!tW2xO7S8y!tWC!|ic4XO2S8z!s:&4tQ4vO3O3S8{!t]$k!|^H!xO%8!05m'8|O7S8}!u2w!tf&!~FI!xK&!tf,~O7S90!tf~c!tfIe!tf191O7S92!xZ~!xZ$1!3Tx%2S93!#__&YO2S94O3S95!x_0S96!xbG9!+Da'7S97!u7w!tf&!vwO!tc08!#6V`!#5&$zQ3dO3Q3p!0=D+S99!#7Xf!su,:!suf!up+S9;!unf!yM&4O2S9<!~x$S9=!wU$h!t6+>!u,dsQ9<!su+?!#6xY!t4F!0F~+9@!sVBdQ3sQ!+Sr+9A!+Mz,!tO:!szG!yU0BO7S9CO8!s$%S9D!s1'!s$5!#U|@!s+$<i2B4__x!#WR$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x6!s4$Ei2F4__x!%k7$Fi2G4__x!t$%Gi2H4__x!t0%H!s+$=i2I4__p!#cy$Ii2J4__p!tD%J!#V3G!$2:&f6!#CP$9Ef8O!%eR%f8Q1ef4!+P9$9FO2f6O2O2S9G!$4$$f8O2S9HQ9HQ1^f<!s[&:!#?R$9I!%fi$9JO2S9KQ1^f>!sH&<Q1ef8!s}&L!%ed+9MQ1^f@!sL&;!t_&N!sn&OO2S9P!u#,;!tp&!#rU'9QO2S9Rf=!u6+=!tY&Sf;!t/%T!se,<Q1df9!se/UO2S9Vf?O2S9W!sL&?Q1ef;!ty&XO2f!$:$$9Y!so,=!uk%!so-ZO2S9[f>!tV+>!uA&\f=!se%]!se,:!#8D%^f@!sV+@!u-&_f:!sV%`!um/!sV%a!sV0!t-%b!u^'c!wg$df@f;O!0K`%9d!w{&AO2S9e!s3&>O2S9f!sm&A!u;/gQ1efB!up&hO2S9iQ1iQ1^Q2FQ1_f@fBO2S9jO2Q2B!#kT'!s+~!s+$!+\c'!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$=!s+$I!s+$Jf0Q5{Q63Q6!'bT,!$|9+1Sp+076!+'\+!#kf%;O!+]u+7!&@N$9kp+079!#a3+f6fKfLp+01Ep+01Ip!/sS%!+@V$!s0$]p!'}:&fp+03kp+03lp+06cp+06h!$'a&6jOM!#b#-O3O6O8Q2QQ1E!+&+$9lQ9l!#pK&?Q9lO1S9mg03>nS9n!#eL%;Q1RQ1dg03@4S9oQ!#o0$=Q!#o'a8!s1,9Q!#o'-:!#o'1:!s\/5Q!#o'=3!sX,O2S9p!#o'@Q7?O3Q7@Q7AO4S9qQ7]O2S9rQ1vO2O1Q29O4Q1]Q9lf0O2S9sO!3tO'3A>S9tf0O1Q9oQ9qQ7eO2O3O2i2K2bspB012KO2S9ueQ!#rg+Q7BQ7fO4S9veQ79Q7:Q7CQ7jQ7~Q!#iZ,1dp!#rB$!,sb'74!s''5UQ82!#r-'1!#gq%!v7$!#iN+!#iK%84Q85f0p!#zK$!xw/!/v@$74Q87O2Q89!s3'!0Z6^9C!#<?'9C!0XHG!%XU%!v{%wQ1jf!-q@$S9x!$54$4xQ1jf!$EV&!}w/!uL&p+04WO2!{J9!{B/9mQ!{53!x#'gO2!w0$!x_'!xU,Q!xP1i!xP%!xJ'!xG4jO4eS9y!xG-mQ7}!xG/!$/80!s/+f5!xB%!'^b,!#ns&!sI+!#nr+9z!xM1!$00+!#mK09{Q1x!sy,87O2S9|Q8!tO-!#m10Q1!#m-K8AQ8X!#bN&9}!sE&!s/]!#_~8!#^f78[f9!s1'_f5!#]X,9~!#^R3!#_5&4Q8^O4S:0f2Q8]O4O4S:1!+lZY!#Y'IfQ8oO3S:2!#U[0:3O7S:4!#G:Y!#EiC!+rD&!#^E/mO2S:5!#^E$:6O3S:7!tc28O7S:9!tcZ!#Z/B!#\4'8dO3S::!tJ2;O7S:<!#S0~!u{$rO2S:=Q9=O3S:>Q!#XYL!u#%:=!u#+?O7S:@!#Rx}!#XYH!yp%!#Rx-:A!tcZ!#UpB!uy%!t90B!#T3fg!#Q8$:C!w$$6!w$+D!#Q8e8g!su+E!{?Z!+}#H!#RI'O7S:F!#;J/O8O8S:G!#O_R!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#O#%!s+$I!#7kD1^f9!#NT'67O2S:H!#MN&:I!#<_&!sF$1Q1ef6!#I0$:JO2S:K!#MY$:LO2!#Nh-9!#JU$:M!sE&N!+jD,f9Q1df6!#J0,:OO2f:!#K:':!sc&Pf9O2S:Q!sb/5!#Kj$:Rf<!sV+<!u+&Sf!%;X$!#Q/,!sS%Tf<O2S:U!sV+!t-%V!#Q'$Q1_Q9ZQ9X!sw&`f;O2S:W!#?p+:O2S:XQ1_f:!#Lu%:Y!sD,!ts$ZQ1jf9!#?y2!#KJ~!#KJ5!#KD%6!#K8I9k!#J|+p+07!#>A+!#K+5!#Jz0!#Jk/D!#BGYrQ2f!#B?El!#B?0S:[!#BB3mO4S:\!#Gc-sQ7|!#Au%!#G^$4!$:#/:]Q!#WH,!sI&5!#JE-!z],Q6!&SJ%!$KL%!yj%^!,-I$!#B\%:_!,4I/1!#AcFBQ8W!#Ac&:`!sE&!s/>!$,iF8J!#~I,jO3S:a!#Am'!t7%b!tV6!$#\%jQ4kO3S:cO3S:d!sV&e!tU'!s/Pb!uEE!s/Qe!s/j!t^j!v\,!$&l'A!w[4G!$&~+!wM,!wO+f!sz'!s/>!uH~!uH3!wy,!t:>!ty>!x`J!#II0S:g!#IR0!s$~!s$2!$&L=8_f9Q8ZO4f2Q!$&0/:0f3!#JG%!#JDB!#Eo\93!#G8%h!#C|M!$$w88O2S:i!#IX%!~l$k!#C83l!#H1}dQ:CO3S:mQ!#yYR!#l1+:nO7S:o!ttw!tf&!#G~Ik!tf0O7S:p!tc}!wi+!sSBh!tc4q!x>}9<Q94O3S:r!x>T!#G4/s!vVxr!vVT!tc0t!#L$e:5!#L$%uQ3sQ:j!tZ+!#K}c:5!{v+!$-1Z!t4F!#3=%2!#Hf'!,I6&S:x!voBwQ!#Ms-!uj-!#3E]!#3K'wO3S:y!vz&z!tx$!#6%&!1D_%fO2S:{O!xlI!#SV$:y!t{+!#NQ&|!#NQ|Q!#DG=!#Kv'2Q5|O2!#u|/:JO2f2!#LE01!#Lw$!#MV,}!s\,:!&oJ$!sU-2Q!#Mv&S:~!#My'9L!t#53Q1df7!t#-;0O2S;1f5!t`+5!tq%3!s_17!#G;$;2f;O2S;3!s=&;!#NW$;4f7!sV18!sV&5f7!t$+7!#NT$;6f8!#NT&!#w1$!t\,7Q1ef<!#Q5$;!vD'`f<O2S;9Q1^Q:ZQ1_f9!#vI$!#IU-f9!uv$;!#vK,!t+%2f!#Oi'aQ;:!#N|~!#N|6!#e~,!&b{,!#Nj7p+079!$qK$!#Ns-6f6!#rc>!#Ng/B!#Ng-Q1dQ:]Q1`O2S;;g03B;S;<Q:]O1S;=O6!v],9oQ7BQ7pO2S;>!v_0!sA']O2S;?!vk-1dQ;?!,[g$1dQ;>!$ie%O2S;@!#N|3sO4S;A!#N|-vQ7{!#N|%!#Nh$!#P]=<Q1Rf1O!&<S'!#PY777!#PQ-!#Ns$!#kI-:]!$\p+>Q7>p+042!tP&7>!}^$!su%p!#p]:Q77!#p[3!sa$!$YK,1b!ts+1S;B!v-%CO2Q89Q7>Q;C!#pw^!$-,`!$83$O!$pl'S;D!$/1k!$CV'@!,V7+!1L3H^Q!#r_&4OO2S;EO!#r_0!vz%yO2S;FO!#rj3Q77p+040!#rh7;;Q!{L$!#rpLpO!$qN$!z%B!sT&u!#ruAvO4eS;G!{[-!$c='!'#a'!|l&uO2!s1'!$ck%2O3S;H!sz4zO4eg03B\!sy%O2S;IO6!s$,g03C=S;J!s[/!$e^%fQ80O3O4S;KeQ;Kg03DJS;L!sB$!t3';Q9qO3S;M!s['z!s/'!$ev%Q!$fV+!$gS%Q!$h-+f!$el+!s$'S;NO3S;Of0O4Q!te+;Q9qQ;OO4S;PeQ;Pg03E^S;Q!v3$!%&8&>Q6hO2S;R!%5G<7>Q6iO2S;SQ6kO3S;T!sG6lO2S;UQ6mO3S;V!sG6oO2S;W!%'I1S;X!sQ52dO2S;Y!$s-%9!sN%Z!sN6^O2S;[!$sV-S;\!sN6eO2S;]!zC$!#8V&!sS%^Q3WO2S;_O2S;`O2S;aO2S;bO2S;cO2fCQ;QQ;TQ;cf?!s1$VQ;bf;!s1$XQ;af:!s1$ZQ;`p+071!s4$\Q;_p+070!s4$^Q3W!$z5%PO4!s$/!tw,!wC$Q!$+$'>!$+$b9!s1,:Q!$+$-;!$+$1;!s\/6Q!$+$777!$'lN;dQ7]O2!y\1;S!uV&;dQ7EQ7^O1S;e!sL4U!sL1`O1S;f!sL4W!sL1_O1S;g!sL4Y!sL-!sD5[!sj1bO1S;h!sL4]!sL1cO1S;i!sL&3W!#<u$!s$'S;jeQ;jeg03F9Q;d!z8&c!%2k$g03GGS;kO2S;l!%Rq%;kQ1yQ7]O4Q2cQ!s=0lQ;e!s=54^Q;f!s=56nQ;g!sk6OQ7!s=7UQ;h!s=6WQ;iO4Q2gQ;l!xX3S;!~3$neS;oQ;nQ;QQ1^Q5{Q1!,/G$1!%Is<!s%~!s%=6gO1!s$?S;p!sGA!s$CS;qO1S;rO1S;sO2S;tO2S;u!yQ$!'%l&6jO2S;vQ1jQ6jQ!sM%wO2S;x!sM&6H!v^$!~%&6NO2S;yO2S;!'-=&66Q1j!~<,!si%{O2S;|!t8/!#5R$2S;}!-wr$7!#Hi$!%,B01!,\_9!s%~!s%12M!vuE!s$SS;~!s94<0O2S<1O2S<2!vD3;O2S<3!vD&;Q1MQ;pO1S<4O2S<5O2S<6!x10!#62$<O!st$7Q1j!s8,!sc$qO1S<8O2S<9O2S<!'-i/!#6_%!sc&;!sc$a!sc-!vC8!uF7<O2S<=O2S<>!uF37O2S<?!uF&!,aN&;r!s^%@O2S<AO2S<B!yf'3!yf$a!yf/<CO2S<D!u00!$=A$5!u81EO2S<FQ1jQ<E!#Dr$<GO2S<H!#<0$<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<!sV$PO2S<QO2S<RQ;QQ5{Q;t!,xx0!#Hym4|O7S<S!#~m+@!#W/G=S<T!,v\+9wf!us$UQ4x!#QS3=S<Vf0Q5}!#xj%1\O!,{K=!uQk4|!#[8Gd!#iq$<WQ!$2'/<XO7S<Y!#^7+!#L?J!yC%Z!sn+[!vlI!vi+f1!#W,%0Q!';N+<\O2S<]!#KI$!t0%^!w,5f0Q5{!w&:O4S<_Q;QQ;xQ<Q!s/$vQ;w!wAy!vKA!$kH$eO2!#go/Q!,~kPsg03HU!wC'!,~h$vO2S<`O3S<a!#OZ&!wBQQ1_Q6e!,~^+!~C$5Yf1!t&&bO!,~^85y!%^p&1`!{A~!{AMd!{30!vvK<aQ3pQ!zz+!zwWf0!$1=%Q1jQ<b!zj$!vQ8!w0$!vT$O2!v[;O4S<c!zi$zQ<PQ;QQ6HQ;y!#WX%<TQ<Vf0Q6J!%MB'!2en$!wF~!wFP!%L@'!{>LdQ3pQ6T!wFa6!,~o%jf1Q6N!wE:6H!vS>O4S<d!w>$|Q<O!w>$6Q;{!w>39!$1j++01H!#7z~!#7zTo!2$O$!{j7!#79^67!$`/'Q!#7%9!$4z-!v65O4S<eQ;QQ<2Q<N!w'$}Q<1!#_l^3q!#=RM!v>$u!#=<1!$Q:$<p+06fO!2-]l{!#<+T<0!#aE'!u@H}!{N%<0!$S[6!uG$b!#_q14S<f!wF$6Q<M!s/$3Q<5!{B2!#DW$=Q1qO2!s0$!#iC$!#3a~!#3aM!#cf-0!5>O$3!#3qW!w:&4!w:L!|#6jf0!/6l'!wQ$4!#8@<!#H[$=!vr=O4S<g!w[$:Q<L!s/$7Q<9!sP$!w601!$:OH4y!s+$zQ8OO3!$:Z,<h!sP&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!%<#~!%<#U!%:DCQ!%7~D!$%f\8z!$W,$<i!$0m08|O7S<!tGx!t9&!$5X'8~O7S<k!t9~!%'e'91O7S<!$9tC!%,BD!%+#D!$`@Y8g!#8l39!#8l,S<m!$29a4!$0C$!%&A&!srC!$VD,!#:,L8!#:,,O8S<nO8!$Vv~!#:p-!s%:9G!$TO-1df4!$#y+!$/,/!$TK$!$,z,:}!$/,%<o!s:&:!$0-$!$,t3:OO2S<pf9!ss&M!$,j%!sI%:R!$zZ$_Q;4!$V1/:Tf;O2S<qQ1_Q9N!$Uu&^f?Q1jf:Q4V!s7%_Q;0Q9XO2S<rQ:Y!$UQ$<8!$UO~!$UO:f0Q4U!$ya<9!$,c-!$yW&!+5@$<s!#_Q%>!$,_$<!#bE%>O1f9p!-80&\p+03`p+03ep+03ip+03mp+06kp+06mOC!#?X0Q;QQ<>Q<K!s/$;Q<=!#D;2_!tD,Q<sO2!tS06m!#@Q0S<!#`9+!%\WV!%\8'!%W7'!$Nn/!%V\$<uO!$NT'<v!si4:!$OG<!$S|-lO3S<w!sw%x!sw-y!sw4A!se7!$P7&!sn%z!#:7%!si%{!#;x&!tk5<!s{4G!%[9$<|!sg-!$pb&!s/b!vu6!%\l3!tW,PQ4nO3S<~!v2$=0!t^,=1!t$'!uP+!vD'!sA+!sJ,y!sS3!tU6NQ!w:/=2!sk'2!sY4!%[8,!xf/=3!sY'!s/P!t74!uH5!t|6AQ!y?%!tI$!sM4@!sV4!vz+!$Z{-!s/$4j!yG%=4!#@\,!uG%5!ti'!s/b!uta!x>G!sA,!zBF!uNf!#EK~!#EK~!#EK>!$TtD!%U>C!%S[D!%RLD!%Q=E!%OSC!%N5D!%LoD!#Ddf!%I,D!%HXD!%H'D!%G=D!%Fh[!%Vb9>O6S=6Q!%F%/!#D~L<!$>`+=7!#Dz0!s$7!$u-}B012Ji2L4__p!%F=$L!#>dJ9GQ!%DJ$9KQ9MQ9PQ9TQ9YQ9]Q9`Q9cQ9dQ9eQ9fQ!%?@&fLQ9!410%A!u{$!#Cp[!s+S!#DH[!s+$!%?=%!s+$L!+:N'!#BQ'O2S=8!%?XE9!$KZ3!#CE$!#Df%!su'f9fNfOp!31c&Lp+!2#b$!#Dy<np+03op+06f!#E''l!#D7$N!#E05BQ<J!s/$?Q<A!#bE7!$w%$!s0$p+04Z!#bE~!#bE,9B!|\X@!#ac]!%:l$jf1!sm$!yF4!#a\/9!v1=O4S=9!vr$DQ<IQ;QQ63Q<C!#n^24!$xj/L!#Hu1=:!#Hu`<Q8XO3S=;!#@K%<!#=E&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#Cc~!#CcU!%>MD!$ibW:!$'t0!sSA7!#b,/O7S==!#?8B!%?0[8tQ:8O7S=>!sg[wQ:;O7S=!#A+C!vWX>Q!%;PR!%=8+=@O7S=A!tf}!x?P!tf-BO7S=C!xBD!%?BC!%>#D!%=6D!$43V!/48$!$oI+=DQ=6!#d>E!%=fC!%=9D!#e&,<[!#F1$S=E!#FH~!#FH:!#F@P!#c6$;6f0!$eF&f0Q1ef5!$j;$=F!#dD&S=GQ1^f:!sK&9!$kX$=!%=7&!%<b-2Q1ef7!sg&I!$;4&=J!sL%>Q1_Q:P!s^'!#eC':Q;0!%b[$S=K!sJ$Sf:O2S=L!sL+9R!$mW/1ef:!t4$O2S=M!%;W$!sP'V!%dQ/5|O2S=N!t'%O!sL+;5f?!sL+?!uH&P!#fa/!ua$4YO2S=Qf?O2S=R!sV+!s|%Sf9!uw&!s?$!#hP$f>O2!645$!sR$!$ic,S=TQ1ef?!u/+!%>K$`!t'%V!$E]'f>O2S=WQ1_f>!sB%!5G-%=!$6}0!#J=~!#J=\4W!#J',!#IzI!#gl2!%VZ'9!#J#Nm!#Iu2J!#Iu5HQ3W!s/$FQ<G!#Iu3!$Ix%7!#LM0Y!$Im$=ZQ=Yp!-My$!#J0~!#J0'!$j^/;D!#IVT!$ic$jf1!u7$!#IV<Q=YO2!uS9O4Q1PO4S=[!$`Q0!$`W,!zu&g03I8S=\!$`Y%?!$`Yb:!s1,;Q!$`Y-<!$`Y1<!s\/!&V>%!$`Y2<E!$`YN=]Q7\O2S=!2Vi$Q=^!}0$O!$S^/Q=\Q=]Q7^O2S=!2N`$Q=_!sO>_O2S=!2A>$Q=`Q6N!sO;`O2S=!2BY$Q=a!sx>aO2S=!2Dr$Q=b!$6k$!sO8bO2S=!2==$Q=c!$3$$!sO8cO2S=!20G$Q=d!#xJ$!sO8dO2S=!21b$Q=e!#Zs$!sO8hO2S=!23{$Q=f!#Qf$!sO8kO2S=!2+t$Q=g!ul>tO2S=!1xT$Q=h!/k,&!$bu2!s$'S=ieQ=ieg03JBQ=]Q!$bx$6QQ1DO2S=jQ2u!&gq%7\Q;sO4S=kQ2cQ!s@0^!s@&l!s@4_Q6NO4S=m!s@4`!sZ&n!s@4aQ<0O4S=o!s@4bQ<4O4S=p!s@4cQ<8O4S=q!s@4dQ<<O4S=r!s@4hQ<@O4S=s!s@4k!tj&t!s@4tQ4OO4S=uQ2gQ=jO1S=v!|B9S=wO2S=xeQ=x!#5Z$eQ3Weg03KQ!~c&@!~cc;!s1,<Q!~c/=!~c2=!s\/!&ap&!~c2!#8'$6!sX,O2!~tNQ=vO2S=yeS=zQ=yQ;Qg03L`S={!$s{%?!uk&A!ukc<!s1,=!uk0>!uk2>!$oa5!uk3=Y!#5PO|Q2ug03MnS=}Q2aQ7rQ2iO4S=~O4S>0Q1^Q!ug-!sU$Q!sP&nQ!&`v$1vO3S>1!s^%>2O4S>3!s^?q!sP&4O4S>5!t0BoQ7lQ;iO2S>6Q!&`u/>7!sn&8O4S>9!snB]Q1v!&aD$>:Q3jO4S>;O4S><!s^D2!/px&!/EI$S>=O3S>>!sk&?O4S>@!sk>>7!sP&AO4S>B!$a{$>CO2S>DO2S>EO2S>FO2S>GO2S>HQ;Q!#5U%!%UZ&:!2im$S>I!#?`a!$a[,!#bN@!%=0$!%;R'{!/YsK!#?y/<!#Fn%Q!3S^$!'9h$!#?z6!$b7+^O3S>J!#BKm!$a8K!uc'94!3RX1S>K!ulQ]!ul$df1!%4:%!x%$L!uo9{!uo0M!#Bg2!#;O&!%,#$=|!%5L$>N!%5L0>N!t8/OO2eg03O:S>P!sY$rO2eQ2ap-0Q6Z!zS&=~O3g03PES>Q!zt/6U!sG-S>RO4Q!sl%>RO2!&v&,101eQ>0eS>SQ;QQ>3Q>G!zw,!%]q$!1N2$!tt'!s8%1v!tv&!#HX%3tQ!3YP%7>p!'<'$!xk5Q!$Qt~!xh,<`O3S>T!xk0!$QzJ!x_&1vO2S>!3D2$!x_/!uX-d!$R,2!xT7gO2S>V!v^0Q>V!v\,O2e!w^'1!xL6>2O3Q!xG:>2O3S>W!xG,W!xG63eS>X!xG$5Q>F!%cZ/9!#MA/>Y!s@$!%62$_!%c]+!+%}%7!1>T%!%=U+!%hz%012?S>Z!yI,>YO2S>[!ub'Y!sZ2S>\!xz,1!#m5F!$6r,!$-h$!#m=$>]!sP&!s/>!%c{5!$7-6:c!#<?$S>^!$0f:!$6%'=!tS1_!tA'!s/4!sb,J!sY$!sW&!%]e&!s/?!uPA!#i[H!|n+!&$v1!%]'1!&_a$4O2S>af8!%]Y+6!&%:+O!%]GF!$,Yf!%[q^9=O3S>b!$Lj0:nO7S>c!tGw!t9&!&P>N!%Y_->d!v+}4t!%Y_$>e!v+0S>f!ttBpQ!&KU-O7S>g!vYxe!vYT!tc0h!tcC3!%]\C!#AjCp!&NU,>i!#hZ~!#hZ&!#\:9!%Y1H!%\z,!#DFN!%Wk'S>j!#i`&S>k!#iqxQ!#8>:!&I#$7O2S>lQ>l!#fB+2!$Nr$!$NE%=H!%Vo4:OO2S>m!$Nh,!%VY'!$NE$;4!$Oo+!%VW$9N!$OW%!tE%!'B=&!%|w$>n!t%&<!#fz,>oQ1ef=!#j9$>pO2S>!t&$1`f=O2S>rQ1^Q:WQ1_f;!&Lv$!#>D'f;f<O2S>sO2S>t!#fq~!#fq8f0!#fG/!#fB3@!$O?-9!#M&$up+07!+:%%7!1Pj$7;fPfQp!%Uu/gp!&IZ%41p!%V#&mp+06np+06o!$OA0!#>0/!#D/2!#:?%q!0-i-S>v!#DDC!{}@y!&XU/!{{I!%aS%!#JM+w!{dI!{--df0f!#@x&!#A}'f1f2!#Ar3!x?5!'0:'!w;'!%Q5$!$0:0>xO4!#B6&`O2S>yQ;<Q>YO1S>z!+LI$!#EY2!zp${!'Cy&!#Bu%{!#CQ3S>|!#Ea&7qO2S>}!#Ed44!#Ed=4O3S>~!#Ed+~!#Ed2S?0eQ>5eQ;QQ>9Q>E!#Ed'!&E:,X!#Eh+?!&EI$!#Eh/!sP3?!sP%!#Eo4S?!&Eq&?4!#Er+?!sT$5!su&?1!#Er2?6!$oAD!#E04!$o3+?7!sE4!$UN?!#EO&!sf+8!sf&!so+!s/l!t$J!#E3]!&F\03Q8_!&}y,8]!&G=/?9!&G=>ZO4f8!#EW-!~j`!&iy%!$'}&S?!$HGC!#FLD!%<r=!$G^8:O!$$bE!#Cz\:=!%{s$?;Q!$-a/=@O7S?!&FGw!t9&!#H;+?O7S?=!#D`}!$1/N!#D`-?>!tcZ!#GXB!$6H$!t90?!#EQe!$1S+?!$1+C!#EsEx!{3[?!t{A9<!w\$!%w\+S?!$2a+!#E#&S?BO!$/r~!$mF?!#D~$!#;Y&f2O2S?Cf:!$l\0;0!&D,+9I!$+v49QO2S?D!sI$!&D<,;!$-t$?EQ!$-t$!$m\-;5!&DN&:V!%t>&j!%sr&?F!s3&:O2S?GQ:XQ1^Q>rQ1_f=f!+>D$!#DZ~!#DZ:!s+$=!$H|%!$++1;Q>u!#@'0>!#Dp,!$'z'!#DS$1N!#DXD!#DS%!&CB/S?H!$I~1!xG<!#<u'!&8>@!&8-+!#X\<!&Z?/:0f9!&Z&&?I!#9lB!$@vD!$@WD!$@8D!#6QD!#56D!#4Eb!#9Z$wQ4v!#jq$!&Ru+?J!tJD!~s-w!~q%K!~m|!$;a6!ydG:IQ1^f;Q!&PX&=Q!&PC2;0O2S?L!~e0!&O:$:S!#Pr+!~m&V!~m&!$x/%!#I~&8!#Q_$!#I~8!~5~!&s2C!~M4!#P7+!~WGp!4_]&Np!3R+%!~X2!#P$$!~N4M!#L:$?1!#L:$?NQ;<Q?1O1S?O!#L:7>6O2S?P!sU&Q!#L='?P!#Iw5R!#jx'7O2S?S!#L=48!#L==8O3S?T!#L='?T!#L=4UeQ>9!#L=$<Q>DQ!%gI$!u%%6tO2Q>IO2S?!$=u'v!$?:$?WQ!4Ow%3QOS?X!tN+1RQ6tO1S?Y!&QJ$3jO3S?ZO2S?[!#pN^!#F'<<XO7S?\!}W+!%U[WoQ3sQ>!%LY&S?]Q>K!%}8N<\O2S?!$2K,>UO2S?_Q>L!#q23!#vb'2S?`!yc1aQ;QQ?WQ?Z!vJ&!#Vf3!'rUN<`Q3sQ94!#EI'!uB9Q?W!'rM&!s+$@S?bg03ROS?c!xF+!'`m%!#~/j?]!#}RR?_!#3B3=Q!#}30S?d!#}6~!#}63>TQ3|O3S?eQ!#wLN!uP1!#}6%Q>!6|:&!#YN6=Q!#||0S?f!y7&6Lg03SdS?g!&15'!+EK$!0xC,yO2S?h!'yj+?gQ1bQ1_g03T>S?i!s`+!sX'6x!+EOk!0_J%!+EGC?h!'yi2S?jQ1!+Dh't!+Da-1dQ6tQ3~O2S?k!#6#$lp+034f1g03T`S?m!s^-[Q1<f1O2S?nO2S?oQ1jQ?nQ?kO2S?pO2Q1^Q!s<+!t%%1yO!$<l$?qg03UGS?rQ?oQ?p!sO4Df0!x>$>Q1yO1S?sO2S?tO2g03V0S?uQ?oO1Q6P!#==&j!sY0j!s=&?uQ1j!0er%1i2M1y!sH$!7^|$>S?v!u#$n!'~Q%!u>%wQ?kQ?tg03VNS?xQ!#>R5d!t;0!s19d!sS&!t%$g03W!'%3$!s1$W!#a/$0O2O4O2i2N1m!s]$Ni2O1n!s1$OS?y!w+$t!+&o&tO2S?zQ3~Q?sg03X;S?{!z7&!s%&b!s%$!t]86Q!+'w&bf0O!'x=&>S?|!zP-S?}OBO<O6f0O4S?~Q!wl$X`S@0!-,E17AO1O1O2S@1O1S@!#iK'bQ@!s>&3Q@0Q5dO1S@4!sD&5eO2S@5Q@0!#g{%!-=w$@6!sd,!s>-O2S@7g03YES@8Q1lQ5wO2S@9!#M7$!4]d$@:!t%'w!#M]&Q5x!#An0S@;!t-'!sY$<Q3Wg03YmS@=!s}%!1OS$0000i2P2Ha!v9$PS@>Q!sS$!t1'!s~/!sF$?Q!tg%1vO2S@@Q!t\+!$'G$!tu%!#CL1S@A!s|&!tL%1v!tL,!tF'B!tF0!#4f1PS@C!tF&2fO2S@D!tF,2f!tF+4V!tF3E!tF02f!tF5F!tF0!sh0!sF$G!uf'pO2S@H!uf-p!uf,q!tF3I!uf1p!tF5J!uf1q!tF3Kg03ZQp+07!7VQ$S@L!sR%!s9$O!z;+y!s1,xp+07L!#3u%!t^1M!|<&!#6|2!#mkD!#A7V!$3/$!&Qd'!#[yAwQ3pQ?e!#Y'+@N!#B]`d!tL0S@O!tOG<W!tO-P!#oMP!#C,$df0!{|&Q!#oX$jf1Q1dQ@Q!#8P+@R!sT%!#og&jf2!$5t$5|!sH'S!#=F3<f0!#9n%?O2S@Tp,1Sf=O3S@U!#;'$i2Q7__sat65!s7$Qi2R!s7&!u2%Ri2S!s7&!u=%Si2T!s7&8!s7$Ti2U!s7&9!s7$Ui2V!s7%7!#<9$Vi2W!s7&!&G~$Wi2X!s7&!$7]$Xi2Y!s7&!#qY$Yi2Z5cstr!sW%Zi2[!s5$!sw%[i2\4cstr!s4$\i2]3Hx!sA%]!#7Q%!+ZU%O8!$YV2Q!$=q$!w5%VO2Q>O!#<i%!#Ji%Q!#Jd0@VO1g03[BS@WQ5YQ4Y!'><%!#Js%!wA%Xe!#Lk1>:O4S@Y!#M>4;!#M>=;O3S@Z!#M>'@Z!#M>3@[eQ>!%jH$>@Q>C!#M>0u!#O'&p,1SQ>=!#O#+@!&?|$_Q2@!s>$S@]!ud86uO1S@^!#MJ,@_O2S@`!#MJ^!#M'g!$3d'!&[n%@O2S@aO3S@b!}e+c!#GTF!si+!u~%d!4qI2!#N+G!#My-!$HV$!t^$eO2S@!'LX&1!wH/!}Q/Q!#N,1@gQ;QQ@]Q@_!#N,f@aQ3sQ@!+,FBQ@]!#N,1@hQ!#N$-u!#N$o@c!#N$R@f!#4~3!#N$3@i!#N$~!#N$3@b!#N$$@j!#N$e@e!#N$N@kQ!#KO/u!#KO2u!#KO$@l!~O%m!#KO%Q!#KJ+u!#I$$@n!#JY%@lO2S@o!#5U$!s<+!sr%!#9n+pQ?rQ@nQ@o!sJ3?sO2S@qO2Q?uQ@n!#J~?!#JY'?wQ@lQ@qQ!#JI^?y!uw$u!#Ib&uO2S@r!#Ib$Q!#Hd/@sQ@pQ@2Q@3Q@4Q@5Q@6Q@7Q@9Q@;Q@>Q@?Q@@Q@AQ@BQ@CQ@DQ@EQ@FQ@GQ@HQ@IQ@JQ@KQ@LQ!#AA~!#AA5@b!#AAS@j!#?p,!&om+!#?{\!#5+$u!#?{0!y3/vQ!#?\6Q!#?E&!s+$Q!s+$R!s+$S!s+$T!s+$!sJ%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#=qJ!u'%!$2S+>N!#7/-!{R$!#;C8@wO1Q!#=|$>=!sm$!#=|1x!#=|3>O4S@y!#=|4?!#=|=?O3S@z!#=|+z!#=|4{eQ>@!#=|$BQ3W!$1S%!$1;'?3!uj-!$;b'@|!uL3@Q1Rf0!uK+!#Z#'`O2O1S@}!uS-!vr$?S@~!#?8%?5Q?6O2SA0!vO$|!vO8?!&f'03jO3SA1O2SA2!#t+-!~F7!s%'!#sf$!$1Y+IQ<zO3SA!$1;%A4!sH4M!$2B,A5!sE4NQ!$PG'SA6!sE&!sm+!s/,5!s/4!sJ~!sJi!%^:-=0!u[+!$39&!s/,!t+56!sJF7!sJi!%`05!+>-3!$7#-!%b5$!#yQ%!$UF,!w;~!w;5!y?~!y?&!v5,!+<v,8W!ul+SA!$8d&!s/,!t75!sJ~!sJ~!sJ~!sJ~!sJ~!sJi!$>^H!s$~!s$~!s$M!#Be'!$,;D!%GUD!$?vf!$-ID!'_0D!'^-D!$?/~!%F=+=BO7SA!t}D!$/~~!$/~+!$<pf!$02D!$=:D!$0T,!#IO9>jQ>w!'3T&O8SA:!$<g2!$1$~!$1$%!#BZC=GQ>nQ>n!%Di';4!'[4&A;!#E8'f4O2SA!%E1&4Q1ef9!$Yv$A=!&I++!&&9$_Q:V!%EC$A>!$1i-<Q9ZO2SA?!+$>/67O2SA@!'1Z1f=Q;!s?$A!'2q/;8O2!$Zp%!sP+>Q>oO2SAB!%Dt&=S!$=K%!%E[%afAO2SAC!sV&A!tA&D!%F%/!tn$4YO2SAEfA!tA+A!%E5$AF!tn&!%gm$1_Q=TQ9hO2Q!%DZ%iQ1_fBf!1j\'!#KQ&f@!tK%G!#KO'AG!$qj5!#k2+!s+z!$4Pa!'\8;!$4GRf!$]O&!$4M2]p+03^!$]cKK!|/$!$]c&;QQ@|QA1!#^wf!#bG$4v!#^wC|!#^w1AH!#^w-?!-I\+?HQ?M!$%X'Q!$%S,!#ML&!$%X0!#O2'AI!$%]4Q!$%X8!s95!$%bh!u~EAI!$%b3AJ!#]9+?2!#]91?2Q!'5A$O2SAKp+030!#]6-!$\@4@!v&%L!#]N$AM!#\l+AL!sq$SANO2SA!#l0%!sG2!vl+!t?%PQ?rQAMQAO!sO4!#\J,!sZ&1SAQO2SAR!#]s$AM!#]sKANQAR!#]sbALQAL!#]s%ALO2Q;BQAQQ!$$OM?|!y/8!#^X,ASQAP!#^Xq!s%;!#F2$!#U<-!#Tr,T!sE4<Q<z!sE+!+cZ&!s/,T!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#S]~!#S]~!#S]y!$mm48_f:!$m$+!$mm'!$mK&5!%47%:O2SAVO4!'jU2!sk&Z!%4F-SAW!$mrF!'^1y!%Gy'iO3SAX!#q-S!sg%AX!+d8$!#q9'AY!#TQv!&[i%f!'&?$AZQ!%svL!u_+!'m2$93!'m#$A[O3SA\Q!$lF-O7SA]!u5~cQ:uO3SA^!u5$!%Un$CO2SA_!u@NA_!+;J$A`Q3!+q+0Aa!u2w!t|&!w3I!vo&!tc/b!tc}!$qGI!yE%!tc0!%<Aw!'kJ$!x;J!x,%!'kJ-Ad!tc}!vHP!tc0e!tcC!#PlCp!sw,!sra!$g'$i!$g''A[!s}h!%9@$i!srJ!%;,:E!t4A8gQ!%~c-!t6-!sw:!$A}HA\!sw+!#_^+f!#_V~2Hi2^5__x1!#N4$!2{9&!s%<_Q1`f5O2SAg!$&D+1f7O2SAh!$Bu-QAh!#Qu2i!#]D%:P!sO%!sb$2Q9F!$v0$!#]d-:Q9Q!%}_%AjQ!%}U,1df;Q9UO2SAkf4!sl+4!&dj$!#^R-A?f=O2Q!%}A&!%|b$=P!%|X%!#_D%^!#_],!tQ%!$vK$;O2SAl!t'&?!#^2,9XO2Q2FQ1^Q=VQ1_f?f@!uT%!#UZ%f<f=O2SAn!%|V$!+e]&>!#bN%!/is%!#^[~!#^[I^!%<|1p+07I!#W\%NO!%<w,G!#VK$p!#^^%N!#^^$L!#^z,@T!#^a+:f=fIp!+_W-40p+045p+049p!+W8%7;p!'&e%7=OF!#\x,!$08~4Q?NQ!$ly&?R!$+D>QO1Q!$,3/SAq!$/`37O4SAr!$/`4A!$/`=AO3SAs!$/`'As!$/`3AteQ>Be!']A3g03[b!s{/!%t,$!s~$O2SAuQ=~Q2cQAuQ>2!s/'4!s/'8!s/';!s/'?!s/'AQ2gQAu!'Vp3AvO4SAweQAwg03]1SAxp,2fxQ1{g03^CSAyQ1|!s%~!s%~!s%~!s%~!s%~!s%47tO1SAz!'Rk2!s$~!s$~!s$~!s$<SA{!}Y$aQ3jQ2gQ2aO1O3SA!}o$1?Q;kO1Q1]Q;kQ7e!$2Q$!s<2i!s<8l!s<8u!%yx%!s<%!~&,SA}Q;mQ=wQAvp+0!'p2$!%yCX=!s1,>Q!%yC-?!%yC1?!&0K5!%|088!%fL/!%yT?SA~Q7?!%yU$Q2!/\o%7@Q2Xg03_aSB0Q7yQ73O1SB!t3$;kQ7E!$q=%!s4+!'zO&!s9&;e!sB,!4VP$!s4+1!s406!s407!s408!s4,]!s~'f!sF,7F!sF,u!sF'h!s/&>6!sA'oQ;iQ7y!#l,,B2O2SB3!sG'l!sP,7eQ!sC%4!t5-M!tc/7N!s40O!s40P!s40Q!v+,g!s=-S!sK0T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[O1Q2g!z|%3!s$aSB5Q2cg03a0SB6g03b<SB7Q!%}}%!+%P&u!'kH$B6QB7!%||%29QB3!s=2!,bo$B4!'k_$B6!tm'SB8QAzQ!&-s$!&1^'!&1M'!&1<'!&1''!&0r'!&0a'!&0P'!&0?'!&0-'!&/u'=uQ!&/~11}Q<@!ts%!s=0!uN&!sB8~!s=820!s=9!sk926!s=97!s=98!s=99!s=86{!s=87F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!&8%:!s$cSB9!tA$}Q7!|s%}Q>1!s8'q!s8'7!s/':!s/'>!sA-gQ=}!~U,:!t%,;Q!#HR'=}O2SB<Q!&0l$!t'%7rO!#3;$<O1O3SB=QB:!sX&!s%%;kQ1DO2SB>!--$$B?Q;kO2SB@Q2uQ!s4$!s/$>Q6QQ2u!sV%!,m:$O4!#:k'4!#4z+!s^A]Q2fO4!$iO$7l!sYHgQ2E!sY+i!t4J1v!sY+e!ux&@!#?x,BAO9SBBQ;OQ3VQ2sg03cHSBCQ1E!+/y$2SBD!t$$!s9+Q!sU$O4SBEO2Q1JQBDg03dWSBFQ1{QAyQA{Q3jQA|QA}g03e^Q2V!#A-%!%#m$A~O2QAvO5SBGQ!+12&8QBEO3dQ3kg03g0SBHQ16f0O1Q16!+<4$!+#n$6f2O1f1f0!+55'6[f3f2O2!s/%!+42$B!3?h%!sI,!'fk$!s/$0O2!sc&6f3O1f!3OV,SBJQBI!sB&4O1!t$$!sB&g03gN!-Rt%3f0n20!#P;&12!s-%0i2_2b!#RK$_i2`2b!2h/$`!s+$OSBKQ!uM4B!&S'$_!s+$`!s+$OSBLf0Q1<Q2WQ1RQ2VO1SBM!$'G%2V!w=%!uM$!sK%!uO$Q1<QBMO2O3dO4i2a1HpB212aSBNf4f3!u/&L!-&s+1^g03h2SBO!&@1%C!&@1b>!s1,?Q!#El-@!sL'!$7>+!sQ,!&O-&!#El79!sX,O2SBPQ!&@EMBQg03i=SBRQBBO1SBS!yL%^Q2`!#Vi%!9mG$3jGSBTg03kUQ;mg03lcO2SBUQBSO2O2Q2iO3SBV!+/-%1K!yc%SBW!+5i%!33=%SBX!#[P,0!w#%mlSBY!#V%%AQBQQBBO4!-/'4!36N%7!36N$SBZ!-/-'0!+0D%!uD$o6SB[!uD&\O2O1g040>SB]QBQ!se$g041KSB^!sJ&_O!3LO$!#Y/$O!-'m'!xt/Q!xo+D!xoc?!s1,@!xo0A!xo2A!s\/<!xo?:!sX,!&HgOSB`Q!x_0!x-+!w}+!/6@%SBa!w}2Q!wx+BQB`!wx:!/9L%7!/9L$SBb!wx5`Q!wk%QB]QB`!sv&!wY9!-5BI!0F<%7!0F<$SBc!-5E,74!-3`%SBdO!-3cV!0F6-7!0F6+7!0F67!'&}'C!}P%e!-3c?!0F9<7H!|Z%fO!-3f5SBg!v?&!-Ey1!zv1F!zvcA!s1,B!zv0C!zv2C!#5E5!zv3Be!zePh!ze=BfO3SBi!z\<DQBh!z\/!x}-!zB+h!zB/h!s\&!zB3!vl0G!vlcB!s1,C!vl0D!vl2D!#3B5!~d9=!sX,!~dRjQBSf1!v}5!z>+I!~d'k!w-<EQBj!~d:G!}G&E!}0&l!}G-!wH&j!wH/j!sv&!wH1!~\J!0LG%7!0LG$SBmQ!~HZ!0L,-7!0L,+7!0L,77@!sD,O2SBn!~H@!0L0<7L!~H%o!~H9p!~H8!zT+I!zTcD!s1,E!zT0F!zT2F!~x6!zT9?!sX,!zTRqQBSf3!zT51Kf6f1O2QBoO3SBr!zQ<H!v5&J!v5cE!s1,F!v50G!v52G!~A6!#5Q3n!u|Ps!#4k/m!|I+4!|I's!|I/s!un%!|I3!v`57!$~_$!z2$!:/t%SBt!vi<I!vi&K!vicF!s1,G!vi0H!vi2H!s\/C!vi9!yx%A!sX,!yxRu!#4_9K!#3J%I!#3J%v!w<+5!w<'u!w</u!sS%!w<0!#4]I!7X#%7!7X#$SBw!#4]Z!7We-7!7We+7!7We77D!sD,O2SBx!#4]?!7Wh<7!7Wh;SBy!#4Z7!zE29!zE-!1s7%SBz!zE<L!zE&N!zEcI!s1,J!zE0K!zE2K!z{6!~04x!z4P{!~00w!yr+8!yr'{!yr/!un&!yr1!v2/M!v2&O!v2cJ!s1,K!v20L!v22L!s\/G!v29!y}%E!sX,!}QR|!}Q:O!|>&!:,q$SB}!v]+9!v]'|!v]/|!sS%!v]-!}OJ!0S2%7!0S2$SB~!}O[!0Rp-7!0Rp+7!0Rp77H!sD,O2SC0!}O@!0Rs<7!0Rs;SC1!#?'8!yf'!#?3&Q!yfcL!s1,M!yf0N!yf2N!}P6!yf9G!sX,O2SC!yiPC3!}-0~!yO+<Q!+d7-R!umcM!s1,N!um0O!um2O!}36!um3C0!uYP4!{a-C4p!z}$!{a0!{L3S!{L&!9~I$SC!-aQ+=Q1R!#z=$C6g042TSC7Q!s%$!sV%?Yg043\SC8Q2!/wh+7P!{<1O3Q@^Q!sJ,X!sJ9!+qa$!$gt4!4R'%!+qn$C8!#s;'!x|%I!tB,O2SC9O2O3SC!/zU$O3SC;!$e1'!un%!uT3!xb+S!xbcN!s1,O!xb0P!xb2P!s\/K!xb:9!xbP<QB1!xb+!}p&B8O3SC=!xe<!/Q4%7!/Q4$SC>!v7+>QC6Q!xX/RQ?YQ!xS2Q!xSF!sJ4SC?!xV<Q!x0%@!&$$$CA!x\7J!tK,!#4v$BO3SCC!uZ&!#5?$ef0O1QC;!0my%CA!xD$!ut3!1yt%7!1yt$SCD!ut+?!ut3S!ut6R!utF!sJ5!%Bu%!uM4K!s|,!vF'E!uJ+012?f0QC@Q;<QC@O1SCFO6!{5'!w|6!w%$C@O1Q!v=%G!xq'BKQ!#jO&74QC6!#jG%73!#jG174!#jG'C6!#jG%!#jB$!#C;&L!sM$3Q!:kC%<!sj$dO3QC6O3Q82Q1=QC6Q1=!w?5W!w?&U!w?&H!u7+Af0!w>0U!w>6T!vr/SCI!vK%J!wD6!sP2K!#3j,!z72T!sH%L!w`7M!tF,O2SCM!t>%!/au$O3i2b1b!wh$bSCO!#b9%!wb+!uk-!$1q&!0gb$SCP!uk+@!wQ$!ul-T!ul6S!z+FS!#6O9!uc2!0gS$!u`6L!t:,!zB'!#8_$O3g044YSCR!#AiF!1{[%7!1{[$SCS!#AiZ!1{A-7!1{A+7!1{A77O!sD,!u4$!#Af<!1{A<7!1{A;SCT!#Af2fAQCR!u~>!/Ye%7!/Ye$SCU!x`+B!#hO+!v7X!/Y\-7!/Y\+7!/Y\77N!sD,!v7,!:a\:B!/?G0fBQ2^O2!vW&!/Y|41KfD!#Nz,!/Z&;SCV!v]'QCNQ;Q!#4k&!~Z-!{m$N!v4]V!sd$!v5'TQCIO2SCWQ!}i$<SCX!un?AO5SCY!uq0A!,'l$CZ!ut&SO1O3SC[!uw3C!uw-Y!uw5SC\O2SC]O2SC!sv$_f0Q;QQCXQC^g0453!/FwW!uh&JQCWQCKQ6uQCLQCMQCMg04!/OlT!sz,!yA$!v`'Q6tp!~x$?zOAQ@r!&%R&dQ1XQCWO1SC`!z10!sF+!#3{'C!&cx%!&hJ=!&h5a!+Az$!$j8$:w!$j8$Ca!$^II9@!$][B!,;$H!t?+!$][$!%_\N_Q!%xV$!ve'Q50O2Q4xQ1^Q?C!$\H%ef3!'W^%!$Y=3!%xB-!&mr2V!$W]$Cp+07D!#=Z%!&l}'!%:Q&C!'M'%C`Q1hO2O2e!x6'xQCMQ!,<F$OH!zt$YQC]g047e!|V8p+07WfAQ2hp+07Kf9Q3kO:!s_$[QC\!#>V%!|:%W!#3a%=!|Y%f0!#3l-!#<A$p+07IQCZf9Q2^Q3V!$#n$Q2^Q2!tv$O2O6!}E%f;f1g049:f1Q2hQ2hQ3kf0O5O2i2c2Hr!sv$c!s+$0!$VW$SCb!s/%i2d3Hms!v3$d!#@s$!s2%i2e4__rc!s4$e!sb$di2f4Hinv!s4$f!&3a$n211100001012!s/$0!#K8$ai2g3Hf!tK%g!sSEh2H!:mx$h!sRC!#9x%!sL&0!sL-12>000i2i1e!u-$ii2j4Hsok!s4$ji2k3Hfb!s3$ki2l3Hv!s3%li2m5Hpin!v#%mi2n4Hsc!%|t$ni2o4Hsc!%8C$oi2p2Z!tX%pf0O1Q2zQ78O1!,@W,!/#k'jQ!,>L2!,>^'!,>p'wQ2iQ7xQ7u!,@l'4SCc!$4_'3SCdO3SCeO3SCfO3SCgO3SChQ!-}THQ!-}O283Q86Q88Q!-zl@!%GkA1!%544@!%^63B!+=3$CiO!%[5'Cj!s^&!s/>!%c{-!sy3C!+Cd$Ck!sy-l!sg'l!sg=!+C-6!sk%!so-m!so<!-sW%OO2SCn!t'4!'6X'CQ8QO3SCo!s}0p!s}'!s/4!t-+!s{,:!s{4!u$/o!#Ra,!%ak,!vtG!w@Q@!vW@i!vW2q!w?F!%d<,!+Hj$!sf-r!sf4V!so@m!sf2s!u?'!s/>!t2'!t{+!vSk!sw,r!tUF!t^~!t^'!{v4!{?5!sAH!t:A!%36~!%36L!%1f=!&xU,^O4SCtf:Q9~O4SCu!&xF18]f4QAV!&xz-Z!%2J-!#;x$!#C-Bg04:KSCw!#CJT:=Q3gQ3o!#A{&6SC!%Z+C!+G:~!+G:+!#DD98tQ8rO7SCy!sg[wQ8uO7SCz!sgZ=6Q8xO7SC{!u[D!+H?~!+H?~!+H?W!&8x\!&xA+C|!'#%:?O6SC}O7SC~!tW+!-ee>O!%`yx^!s+$!+#d]1!/>%&6!/Og$3O!#Jn$SD!4$`+f8!%^H$D1!-<H/=F!+ez$O2SD2Q?GQ?G!+#D+S!%b#&D3Q!-d],>Q!%aj,SD4Q1^fBQ1_Q=N!s;+5Q3HQ!-cb$=P!-cQ%D!,hR&9[!%`0/!%aK+SD7!%aN-;7O2!-bZ&9b!%aK$SD8!%aN+B!sl+BQ67!%%t&SD9!%%w&E!sI05|!-e,'D:Q!'8l$A!&yO$wO2SD!,GF$!;L]$D!#\b$mfKO2SD=!s@&@O2SD!-h'&C!#OM,1ef!4;U%D?O2SD@Q2!%&+$!%b7%DO2SDAO2Q2o!#OX1!s+~!s+-!%&A[!s+$!+KC9jQ77!'}e$DB!+K<A!,f:$!-?_;p+!-cb02!-cd]40p!-ci6Q!#S6-!,g[%9ueQ!-_K2CgQ!-Z<1Cf!-Z<W9zQ9{Q!-YB?!#K\T=!-YH,DC!sE&!s/]!#A+8!#?l1!#?G3!'8g+AVO4SDDf2Q!%Iq$SDE!#[EB!#?8V8c!#?82DF!#>&\:3O7SDG!sgC!%x-D!'#QD!+=;~!+=;`!-R]%!/8G'DHQ=6O7SDI!t<+!-QI0!#;C~!#;C1!#;:O7!#;:2J!'#_$9JO2SDK!#__%!+;=+9!%;T&!+:|$Vf:O2SD!%<M+:T!%u5&A@!+zR/;2f>O2SDMQ1_Q9\!'Qk&^Q=WfCO2SDNQ>qQ!'Q3$;9QAnO2SDOQ!'QA%jf;!%s4n!#7vmf0Q!#7e%6!#7YN!#7T+!#7c$!#5_'2p!-P<B!#7H$!#7C-H!#7C5:[eQ!-O'2Ce!-#,+!-Mz&!#6CTA!%i/,DP!#5e&!s/=!&?>-!si+!s/&!'i'-!-Mr1DQ!tH6:c!sE+!/K\&!s/QQ!t~E!s/QR!s/j!t^~!t^~!t^EQ!tUa!wvJ!#<x0SDS!#='2!s$~!s$0!%aiB!/ON%!'nr/DDf3QAWO4SDTO!%a6C!#=RD!-KLD!-IxD!-H]D!-GBD!-EqD!-DVD!#=39DHQ8tO7SDU!#<^+|!#<^~!#<^1!#63CDJ!#NI+3!#PJ%V!#PJ0I!->8-!-?2$9I!'g:/;1!-en/A=!->j44!%RF$6!#OM%Ef4!sf/5f=O2SDW!sB$S!'J&/=Q!,8k&D1!+Oc+=WfAO2SDX!t,&=!$2U,DYQAoO2Q=WQ!'gG,!&32-1dQ>s!#O=-df=!++?/f=!&3'$DZQ>s!#=d~!#=dN!#=X$!#N63Q77!->zR2!->|@!#=O4!%Qo-;!-6C';@eQ!-=X2CdQ!-55-!#rq+f0Q2zQ;HO1!-4o2CcO4eQ!-4b0Q!-4]9ChO3O4SD[eQD[Q!-4X$!-4H'CcQ;NO3SD\!-3a5D\O4SD]eQD]Q!-#@';uQ<RQ!,lD-!,d\-!,`P-!,\`-!,XL-!,SrD!#@GS!,Sx+G!,Sx/D^!#9?&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#o]~!#o]U!#nTCQ!#maf!,SCD!,RRD!,Qa~!,QaDtQ!,P|F!sd:C|Q8w!sd-!,Ok2!#U@~!#U@'!#5UFD0QD2Q3HQ!,OG$9I!'`b/<p!#?B/=I!#i@&!sF&?L!,O=&9N!%ii/:T!+hd&9S!#U82=O2SD_Q1_Q=!+#}'^fA!#Tn$!,OV%DN!sb$UQ>pO2SD`QDO!sF%!,OY_!#>Nm!s+$If0Q=Z!,Ot;!+b@$!+g+/!,Oh>5!,OjE43p!,Oo+G!#U$/!,Oo6!,O26!#;YJ!/{&'!s/?!0$2=!$&\'!,MG4BQ!0%U$O!#Tv+a!so=V!$'V6!s/%JQ<~O3SDb!sr0c!#6{&!s/4!s{6;!#Vv>!t#'O!$/d1!v:H!s/GS!vUF!+Bd4O!$-N,!ul+d!sz'T!s/E!sS,S!uH{!t^~!t^P!z`4!z%5!sAG!t:B!#=z~!#=z~!#=z_!$+]f!$+>D!$'wD!$'X~!$'X~!$'Xz!$&I,!sj;!,M;~!,M;Y@O6SDe!,M;0!,L^FO!$+`~!$+`5i2q4__p!/kw$q!#<HP!#BL$!$+1$D3QD4QD5QD6QD7QD8QD9QD:QD;QD<QD=QD>Q!$$r&fPQD!6oi$fC!,Lz~!,Lz4!s+/!$$os!s+$qf0Q=8Q=Z!$$mB!#B+4!#Ar'!,M-55!,M0]!#BD$!,M53R!#BN5BQ<JQ!,ID7!,Ho6!#pVT;Q=;!#=y'!/7`&!s/~!s/~!s/~!s/%!#A{-!$'I,g!sN'!s/=!$Jd5!+^:?!#Bf'!#EU$h!#<q,!tB%i!t#4!#CU6!s_'!s[&!$Fj&!s/6!u1=!'/x'!u^G!s\b!s/,!ty>i!tCI!#Ah~!#AhU!$/{D!#paD!'%+D!$/8D!$F<<:8O7SDk!sgZ=6!,I[$D!#C:C!,H=D!,Fw~!,Fwe=DQC}!#ZX[DHQDe!#?i-E!#?[~!#?[J!#?SW!#sd&:M!$pA$_Q:K!#ZD$SDmQA;Q!0&d,3Q!0&Z,!$Dx$!'#@,9R!$1#,;O2SDn!sB,V!#s_&1df6Q!0%N+!sF'[!&F<,=O2SDo!#sf-!$E<%AD!&Fq2AO2SDp!sB$F!&Ft&!$j`$!#sA$f?O2!<>C$^Q1i!<@Z$!tR$@!#t=-qQ1efA!$l9%Q2AQ1!0$A+!5o^%jf?!,DWx!#Ar~!#Ar,Z!,Dr;!#AiA!#\y2!$A^+!,DwT!#]/,!,gs9!,AH9!,9e%Q!,5n%!,32&Q>0Q>HQ!+|N-!+w94>YQ!+vC$>[Q!+ux&!'L5G!+t0=!+t95!'G<4AQ:dO3O3SDr!#[_0!$45>G!+u[%!sX;!#]u,!+v+-D!$`N&!s/+!sY,C!+u{,Dt!sN'!s/=!unB!#=&H!$-<7Ct!+DE%SD!$Ea+>af9Q!&h?H!#W6E!#Vle!+u,D!+sjD!+r>D!+p{f!#mn=n!#:<,!+n62O!->_~!->_<D0!':?%!#7d$>m!-=D,!$,b3;0!$U\$Q!#mM$!$,b'!#m&$9!+O|,!$,j$=N!#n2%>lQDXQAlQ=U!'7z%!+Og&?!#7p$!'7w&!+Ox%SDv!#7n~!#7nO=!$T;$BP!$T;%w!#7O0BP!+m}7!+mn97!+mpB45p!'786!#mG/Q>xO4Q>yQ>zO6Q>|eQ>}eQ!+h=9?1Q!+g9$?5Q!+fn,p!'[zPN!$&/-x!#4K&!s/~!s/I!#5M]8[f2Q!+en/!+Rl$`!#5JF!#JpD!+eL~@!#3P0!tP;!'LND!'Jq~!'JqM!$=<,!+^}4O!'I8~!'I8E!#5w'!%1{&f3!#GM$!#|7&D!+^;'S!#G//!&h4$U!sS&!$Rb,;5!$RI$yQ!#Hd$!$<e1!#H}%9\!$<e&j!+|i&DzQ1^Q=VfCO2Q?FQ;9QAmQ!#6%~!#6%R!s+$If0QDw!+_>2QBPp!+_AL7!+_CG!#6',!#5~%!$RI/SD{!%-#Y!$Jm@!$J]+!#3`1!#Aw,DDf:!$`E'|!#3Vd!#V~D!#V_D!#V@D!~p~!~p-!#Tn<!#UT/!+^v0O!$r}~!$r}`DJQDK!+_,$!$^H&?!$^H'Aj!~Z+!$]s$A@!#A],y!~I&!,b\'=WfDO2Q!$/^%_!%Z]$!0/0$!$G`-w!#RSc!$nrvDw!#R+9!~Z'!'R,Q7p!+_PB!~`%m!~[8}!&qG,?ReQ?SeQ!+][6?VQ?[Q!+YG-?bQ!+Wv3?dQ?f!++N%!+PQ'Q?~Q?q!'IXj!z$0!'Pm3!$V/3!%-2+!'8[$3O2!%,l$!'9,'!,3$-D~!#43B!+Bx,!sH:!$mtWk!$mt2E0!#3#Y!$k9F!,CE'E1!#zM:5!,$&/@PO8O8SE2!#3eS!#Mq0@R!$jQ%3!$jQ0Q1^QA<f!6mD&_f3!'#=$jf4QDVO!+IC2E3!}X@!#KS%C2!#KS$E4QC2Q!+Dc&fEp+04CO7SE5!{q-!&{9~4Q@XeQ@YeQ!+A,6@\Q@`Q!+<&-!+:^6@iQ!+68'!+5j+!+2to!|h@!|$F!$\v+!y>evQ!xRCQ!x,~!x,4xeQ@yeQ!+/6<!+--$A0Q!+,H0!#{WV!#PR+E6!sE3CnQA!#^x'E!+%2&!s/,6!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJw!#~T-!']~+E!'}p&!s/,!t+5!sJF!t+,!+0M=!$#c4O!-kj$E9!#W@,!tf%:!t#4!%L86!s_'!s[&;!u:=;!s/4!u^X!sA+!$%B-!#jV'SE<!t+i!sJH!t:~!t:4!sJ>!vxG!sA+:!t:a<!sJ7!'Y0~!'Y0~!'Y0y!#Saf!+-1~!+-1+!%5%~!%5%+!#a'D!+,@~!+,@p!%5C,!+'c<O!%5O~!%5OWDJQDmQAlQAl!$','9S!$&~+QAgQ1_Q=M!$'9,A!#U]$!-If0AA!%H,'_!+&u/AB!09l/>pO2!$vf1f?QDYO2!$'%'F!#pv%!sf&E!=SD$!sP$C!%Hj$!$'~-DZ!sF05|!++E'!%HF'IO2Q!%H9$DqQD?!$'#+mQ1_fDf!,wf%!+'1,BfCO2SE!-K8'QE=!#Ww1!$FZ~!$FZ7!#XQm!#XK+!#XHi!+'QX!#sD9O!{v$!+'V3!+&2;D{QD}Q!+#O$!+#++!'zlo!|VE!#J`'!#=n~!#=n&!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJQ!'zF~!'zF~!'zF~!'zF2;Q!1h'/!'zA2;O2O!'z>$!%?dF!'ytD!'x@D!#h-D!'vuD!'u3D!'spD!'rUD!'q:D!'owD!#jJ9E1!%#m0!'km4!#G`zi2r5__x1!'85$!&0a$=!#>,GAgQAi!#jd%:!#jd1!#Ep$:Vf3!#Ep'3!%j>$!#F8-Akf>O2Q!$Kj,A?!-j,/=I!sX3Af?O2Q!$K`&!$K=%D!'l^+!+K`$AF!'l&%1^Q2A!#wI$zQ1_Q9gQ>pO2!1LA&AQ1_fAfB!#wu'X!$K+$!-iV$ef@!&8i'!#Fl{!#FT`!=|G$=f0QE!$'F1C2p!'kH1!'k9NE!'k;@4Cp!'k@6!,#0-!'k@~!'k@+AqeQAreQ!'i\:Q!'h?$Q!'h:+!'Cd%!'_1$2iQ!'_1+E>Q!']t3!'[l;Q!'[g%5O1SE?QB5Q!'To$B9QB;Q!'Hj$BAO9SE@QD\Q3VQ!'E[3!s@$O4SEAO!'E[%Q!'EV1!t`%!'E8/EA!'E8$Q!'AI<QBOQBQQBRQE@O1SEB!'>q7QBTQBUQE!{b%2iO3SECQ!'>=3Q!'>80E@!&fa+!'=v6QB[!tD&D!&m:'!'=l$QB^!s@&EO!'=gHB`Q!u20ECQ!';,B!tm/!':k7!te-!':k%!t]:!&o,>!':Q06!':Q&EFO3Q!'8<BBh!uK5!'5tA!uK/!'5t7!uK-!'5t%!uK4!tL'jQEB!'3Q,ECQ!'3:B!tL/!'2x7!tL-!'2x%!tL2!vi@mQ!vU%!'0I;BqQEB!',~,ECQ!',j?Bs!u%0!''X7!u%-!''X%!u%3!t:,!'';>Bu!t:0!'$V7!t:-!'$V%!t:0!v;@w!v;&!&~&;ECQ!&}e?B{!to0!&{S7!to-!s\&!to1!&{S0B|!sx0!&xn7!sx-!&xn%!sx-!ug@~!ug%!&vBDC3!tU0!&st4C4!tU-!&qb&!tU0!&Xv$!&qH25O1SEGQ!&oM+EH!&oMDC<QE?!&a2$!&m'1!&gk/EGQ!&jo7EH!&jo5!&jU/EGQ!&i,7!&h}:EGQ!&hj86QEG!&hj&5O!&hj16!&hj'EG!&hj=5!&hj,5!&hj$EG!&hj'EGQ!&f-$6!&f-,!&el06Q!&d-'Q!&d%=CS!x|&!&aXH!&a>06!&a>+!&^aG6!&^a,C_f0Q!&Q|&!ux$!&Qu/!s+$!&Qm%!s+$f!&PdGg!sLH!&QXc!tl$i!s+$j!s+$!&QW$!#JT$m!s+$n!s+$o!sp$pf0O1n10212b12001021112i1112!#bf$!&Q}$!7TkI7!5&h%7!5&h870p!0Q[$!&e|^!5&h-7!5&h+7!5&h27!&h|@!5&W<7!5&WMei2s3A1!$1x$si2t3C1!#NZ$ti2u3C4!wW%ui2v3C6!yd%vi2w3P2!x?%wi2x2P!#N{$x!xE+0!xk9i2y2P!tJ%y!xq7!sR1z2P!#P%$z!sR?2!sR${3FRI!s3${i2|3Pz!;H3$|i2}3Pz!{`%}i2~3Pi!yU%~i305Pstr!yj$30i312PS!s2$1i323MO!s?%2i331T!s1$3i343MZ!s>%4!s9'53_H!uu$35i363HGR!s3$6i373_H!u7$37!ucD383_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSC!x-D3;3_H4!ss$;!sSE<3_H3!sS$<!sSE=3_H!y1$3=!sSE>3_H1!sS$>!uwE?3_H!s3$3?!sSE@2_H!sR$@!z3D3A3Hfl!xv$Ai3B3HIN!s`$Bi3C4HOUT!s4$C!uDED5H!zG%013D!tqEE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HPV!sS$G!sSEH2HW!sR$H!sREI2HS!sR$I!sREJ3Hsp!sS$J!sS=i3K2RF!wB$Ki3L2Ch!s2$Li3M2Cp!s2$Mi3N2Cw!s2$Ni3O3Hol!s}$Oi3P3Hao!s3$P!weEQ4Eout!sT$Q!sTER3Ein!sS$R!ubES2Lh!sR$S!sRET2L!v5%T!sREU2Lw!sR$U!{+EV2HC!sR$!xh%<i3W2MF!s2$W!t8C!sL$=!sLH!}_FX3HR!tY%X!sSC!wNC!sl$?!sLH@!xBEY2Zs!sR$Y!sxHL!v/HM!sLHN!x/C!v{%i3Z2MP!s2$Z!w/E[2M!}E%[!tRH!#65E\3Hpb!sS$\!syH@!syE]3Har!sS$]!sSE^3Hsc!sS$^!sS'1!{X<_4El!2%h$3_i3`3Eh!s3%`!xxEa3Ew!sS%!zA>i3b3HS!#;@$bi3c3HRZ!s3$c!t/Ed2H!#8&$d!u>+0!u>;e3AN!t#%ei3f3AN!xo%f!t4Eg3AN!xp%g!yvCi3h4AG!#Ch$3hi3i3AG!tC%i!w]Ej3AG!t6%j!t6Ek5Wlbs!s5$3ki3l2N!#=y$li3m2N!sz$3m!uREn2R!zH%n!sREo2C!sR%o!tm=i3p1a!tc$pi3q2SN!s2$qi3r2A!#>/$!zd%>!t=C!sL$?!|,e!~T+qi3s4_H1!#Df$s!ueEt4_H1!#Dg$t!sTEu4_H1!#Dh$u!sTEv4_H1!#DI$v!y/Ew2R!vZ%w!sREx4_H1!|\%x!sTEy4_H1!#Dw$!#K&D3z4_H!#sB$3z!sTE{4_H!+`i$3{!x6H5!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH!#>ci!sL$!|Rji3|2C!~+%|!sX$x!s+$|!t+Hy!sLHz!sLH!yb~!yb~!yb~!yb~!ybz!sL%i3}2AG!s2$}!sXK~2G!#U{$~!tXCi402G1pB0140!sRE12G!s2$41!tXCi422Hb!sR$2i433H!7|C$43i443Hp!sl%4i453Hgz!s3$5i462EN!s2$6i472GA!s2$7i482GC!s2$8i492E!v'$49i4:3P!#7j$4:i4;3P!#7I$4;i4<3P!#7$$4<i4=3HR!sZ%=i4>3HDI!s3$>!uL$5i4?1h!s7$?i4@1!t7%@i4A1!tZ%Ai4B1E!s1$Bi4C1!sp%Ci4D3beg!s3$Di4E1Y!s1$!$,&$Ni4F2m!tO%Fi4G4regs!s4$Go").
Qed.

(** +0xc4c, the loop's end (a2 = beg, a0 = strm): HCRC_UPDATE(beg)'s crc32 call (ra := +0xc74); else status := HCRC_STATE, +0xc88 *)
Definition cm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
  else ((waddr! (AddrP.f_deflate + 0xc28)) : word).

Lemma cm_endp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xbec)) : word) m s6p_rom) (mkst R (cm_end_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        DI m1 M (set_status Y HCRC_STATE) /\ getr R 10 = zw strm)
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xc14)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold cm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_status; [exact HDI | reflexivity]
                             | (reg1 HR Hfr)]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_status; [exact HDI | reflexivity]
                               | (reg1 HR Hfr)]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.

(** +0xc74 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, status := HCRC_STATE, +0xc88 *)
Lemma cm_end2p : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc14)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xc28)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_strm Y (cset_adler (ds_strm Y) v)) HCRC_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== the COMMENT loop from its head +0xb84 ===== *)

Definition cstr_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrP.f_deflate + 0xbec)) : word) | inr _ => ((waddr! (AddrP.f_deflate + 0xd98)) : word) end.

Lemma cm_loopp : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom)
                       (mkst R (cstr_res_pc (str_loopm n h l Y beg)) M s6p_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 P10 EG GC GA EN HSI HPL UPB Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
  (* the copy and what follows it, from +0xb54 *)
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs' -> getr regs' 11 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> getr regs' 10 = zw strm -> ds_gzhead Y' = G -> SI Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1p.nul_len l) ->
                 Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps DPImg.psegs (mkst regs' ((waddr! (AddrP.f_deflate + 0xafc)) : word) m' s6p_rom)
                                      (mkst R (cstr_res_pc r) M s6p_rom)
                   /\ DI m1 M (str_res_st r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
                   /\ match r with
                      | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => True
                      end
                   /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q11 Q12 Q13 Q10 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (cm_copyp regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q11 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact Q10).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold cm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [cstr_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact A10 | split; [exact SI2 | exact EG2]]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 A10 EG2 GC GA EN SI2 HPL UPB ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (cm_headp regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold cm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A11 & A12 & A13 & A10).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A11 A12 A13 A10 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  (* pending_buf full: HCRC_UPDATE(beg) and the inlined flush, back at +0xb40 *)
  assert (FL : exists R3 M3,
             msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom)
                                (mkst R3 ((waddr! (AddrP.f_deflate + 0xae8)) : word) M3 s6p_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R3 /\ getr R3 10 = zw strm
             /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).
      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbop R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (cm_crcretp R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (cm_flushp R3 m1 M3 (crc_pending Y beg) HDI3 HRG3 C10 (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - pose proof (Hfl Eq eq_refl) as A10.
      destruct (cm_flushp R1 m1 m Y HDI HRG1 A10 (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact HSI|]. split; [exact EG|].
      split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & F10 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (cm_fretp R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  assert (G10 : getr R4 10 = zw strm) by (rewrite (Hfr4 10%bv eq_refl); exact F10).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A11 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A11 A12 ltac:(rewrite Z0; exact A13) G10 ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [cstr_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.

(* ===== COMMENT_STATE whole, from its body +0xb2c ===== *)

(** COMMENT_STATE against [gzx_comment]: HCRC's body +0xc88 or, with output still pending after a flush, +0xdf8 *)
Lemma comment_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (forall l, gzh_comment h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1p.nul_len l)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xad4)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_comment h X)) ((waddr! (AddrP.f_deflate + 0xc28)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_comment h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (snd (gzx_comment h X) = false ->
        SI (fst (gzx_comment h X)) (ds_pending (fst (gzx_comment h X))) /\ ds_gzhead (fst (gzx_comment h X)) = G
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (cm_entryp regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact P10).
  unfold gzx_comment, cm_entry_pc in *. destruct (gzh_comment h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG | exact A10]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (cm_loopp (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 A10 EG GC GA EN HSI HPL UPB
              Hgz0 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & Q10 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (cm_endp R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 Q10 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold cm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbop R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) UPB C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (cm_end2p R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & E10 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_s; exact SIc|]; split; [unfold crc_pending; dsred; exact EG1 | exact E10]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI3 & F10). exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_s; exact SI1|]; split; [dsred; exact EG1 | exact F10]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
