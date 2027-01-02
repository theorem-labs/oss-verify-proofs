From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA StdioFilesA StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pImg2 () := KReplay.lz_vm "##C6K47Corelib4Init5Logic3and01I!sA72ex00!s@29Datatypes4list00I45stdpp9bitvector;definitions2bv00!tF,7Numbers7BinNums1N02!sD=8positive!sKI3I!uV<0!uV:q!uV>3nat00C!sE;6lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC:!skT4D17b3DUA5DAImg5pseg!snf:PAEF_BLOCKK!yMA2I!upY5Cells4cell00K!sje5!tvB1!v3e8!v3$EXTK!|r;1C<!t3]3Tr22Sp8A_j2pImg9img_bytes!s|f9!s|'2@!s}+_!{_%!u&o;j_img!{4&!vD78eq_ind_r!#4<<bool00C46Stdlib5Lists4List7existsbI!x9Z2AS:MainExport5mfact00!uvpm!uu$oversC5!u8&6ZArith6BinInt1Z3add!sC<6of_natC!uY]=MainFactsAsan>!sH$mem_factsK!w=A1!{A:q01!#6>;3app!wt79app_nil_rC!~=_;!yc$!{o&!soY7InitMem:rw!{`&b!xcc5AsanW4AImg5asegs!#:674True!#;}-!sB41!v:`8!v:%wf!wc23Nat!y|$!t'_:!t'%size!}c<:comparison!u]4!sL92!sLH3!#3C76!#3C$!w185False!#=}3!sC%9!sC$_in!}-=2le!#@l=Z01!~,=pow!sa@2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition le_val (bs : list byte) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 bs.

Lemma img_bytes_length : forall A n, length (img_bytes A n) = n.
Proof. intros A n. unfold img_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Section JI2.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jlen := cbn [cells_size csize cells_bytes cbytes]; rewrite ?app_nil_r, ?img_bytes_length.
  Ltac jimg := apply (j_img_cells en inp w V m mo J);
                 [ jlen; vm_compute; reflexivity | vm_compute; reflexivity
                 | cbn [cells_wf cell_wf]; repeat (match goal with |- _ /\ _ => split end);
                   first [exact I | apply img_bytes_length]
                 | jlen; vm_compute; reflexivity | vm_compute; intro; discriminate | jlen; vm_compute; intro; discriminate ].

  Lemma j_amp_errno : exists errv, rw_cells psegs m RERRNO_A [C4 errv].
  Proof.
    let z := eval vm_compute in (le_val (img_bytes RERRNO_A 4)) in exists (Z_to_bv 64 z). jimg.
  Qed.

  Lemma j_amp_aef : (exists bs, length bs = 24%nat /\ rw_cells psegs m PAEF_BLOCK [CB 24 bs])
                    /\ (exists ext, length ext = 4096%nat /\ rw_cells psegs m PAEF_EXT [CB 4096 ext]).
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_j2pImg2 ()) [] "#%xup%1p%2p'2g0000S10g000KS11g000eg001Eg001hg002FS12Q!s%$g002kS13O1O1O1S14!s,%5O1S16Q16g003PS17g003kS18g004ES19g004dS1:Q15f0O2S1;g005DS1<Q!s%gg005cS1=!te%!s$MS1>O3g006BS1?g007GS1@p,1mg008OS1Ag009\S1Bg00:<S1Cg00;@S1DQ1>f0O2g00<DS1EQ1CO1O3O4O2i202bspB0120S1FO2Q11Q!v:$Q17Q18Q19Q1;!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%>>!$[\D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS1GO3Q1?Q!%_`'<dS1HQ1BQ1CQ1DQ1Gf0O2Q!%_L113extpB0121S1IO2g00=oS1JQ16Q1Fg00>IS1KQ1AQ1>O2S1LQ10!%_e&:Q15Q1LO2S1MQ1>O3S1N!tP,!sZ$!tK+>!sO$!tL,S1OO4g00?_S1P!t,,Qg00A=S1Rp,2enp,3inpp,1wp,1Vp,1mp,2mop,1J!sY$Og00BUS1S!t|$L!s+$8g00C3S1Tg00CSS1Ug00CoS1Vg00E=S1WQ1Ag00FUS1X!s1%G2S1YQ1;O1S1ZO2S1[!u}$GRS1\O3g00HjS1]O3i221l!vI$2Q1S!ux$>!s+$8Q1TQ1UQ1VQ!t,$Q!t$$Q1Yf0O1O2S1^O2Q1\O3Q!sm%31n!sm$3g00IJS1_!sf$]O2S1`!st>!$1'$2S1a!su/dQ1MQ1QO6g00IdS1b!w[%!w0$5O1S1cO3S1dg00JAS1e!wy,fO6!t;@:Q15g00J_S1gQ1OO1S1hO2S1i!tS%j!tS/eQ!u0'g00KhS1kg00M2S1l!st$h!tz,0Q1Ng00NCS1mQ!x]$N_S1n!xz$O;S1o!t9$eQ!xB1Q19g00PAS1p!w;$=O2S1qQ1;O3!wW:9Q1qf0!sE&3Q1_!sE%O2!sD+!zp$!v\+Q1dQ!v1+!t;$XS1r!t[$Q1i!uX$8g00Q`S1sg00RFS1tg00RlS1u!y;$SRQ1sQ1t!s+$sp-0f0g00SnS1vQ1mQ1vi241cn0112400030!s#$i251e!tr$5Q1nQ1uf0O6Q1vg00TKQ1vf0O2i261HpB2126i271x!sU$7S1wg00TjS1xg00UFS1yQ1AO2d!vY1xQ1[g00Udg00VAS1zQ12Q!%n7$Q!s3&!s%%4!#3Q'2S1{O2!vv7xQ1^Q!sC+3Q1w!s:$a!s:$!vi6xQ1j!sB$eO?O4O4Q!#3^%IQ1KQ1HQ1GO2S1|!#3Y3|O2S1}Q1GO3S1~!#3Y-!#4~/!sO$!#3Y,20O4Q1P!t$+21Q!#3OFHQ20!vS'|!z-'!{|/H!{|$HQ!~|$22!{_/!vD1G!~m7!sd+!~m'23!sh43Q!~X6!s_,Q1G!s`%4!~X2}Q21O6Q!~S&|Q!~K$25Q!~F&|O2S26O6!t%@!w9%gQ20O1S27O2S28!t<%9!~A9Q1kQ1l!vV$7!~70~Q1mQ21Q1nO4Q1o!sx$e!vx49Q1p!vI$=O2S2:!}{6!ve+9Q2:!}{5G!}{+2:!y:$!v#,25Q!uf+9Q1r!tQ$Q28!u5$!zk%yQ1H!|4-!te%xQ22Q!{\5!tW%xQ23!{\524!{\'!tJ3xQ29!{\/O4o").
Qed.

  Lemma j_amp_stdout : stdout_file m stdout_init.
  Proof.
    unfold stdout_file, stdout_init. cbn [so_active so_buf so_first so_lbf_nl].
    let f := eval vm_compute in (le_val (img_bytes RSTDOUT 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDOUT + 136) 4)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), (img_bytes (RSTDOUT + 152) 80), (img_bytes RSTDOUT_BUF 1024).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|].
    split; [jimg|].
    split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros _; reflexivity.
  Qed.

  Lemma j_amp_stderr : stderr_wfile0A m.
  Proof.
    unfold stderr_wfile0A.
    let f := eval vm_compute in (le_val (img_bytes RSTDERR 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDERR + 136) 4)) in
    let e := eval vm_compute in (le_val (img_bytes (RSTDERR + 40) 8)) in
    let we := eval vm_compute in (le_val (img_bytes (RSTDERR + 32) 8)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), e, we, (img_bytes (RSTDERR + 152) 80).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|]. split; [left; reflexivity| lia].
  Qed.
End JI2.
